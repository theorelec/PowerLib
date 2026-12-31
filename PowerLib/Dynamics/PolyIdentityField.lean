import PowerLib.Dynamics.PolyIdentity
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.NormNum.Core

/-! # Kernel-checked polynomial identities with rational numerals by reflection (foundation)

A polynomial identity `lhs = rhs` whose coefficients are rational numerals (`x / 8`, `8⁻¹ * x`,
`3 * x / 2`), in any field of characteristic zero and in any atoms, holds when the normal form of
`lhs − rhs` has an empty numerator. The normal form is a pair (sparse integer polynomial,
positive integer denominator) computed by executable functions built on the sparse polynomials
of `PowerLib/Dynamics/PolyIdentity.lean` (`merge`, `scale`, `mul`, `pow`, `const`, `sgn`): a sum
is formed in balanced rounds of pairwise sums, each over the denominator `a / gcd(a, b) · b` (the
numerators merged directly when the denominators agree), a product multiplies the denominators.
The check is decided by the kernel (`decide +kernel`), and its soundness is proved once
(`eq_of_check`). The tactic `poly_field` reifies the goal and runs the check;
`linear_combination (norm := poly_field) e` uses it as the normalization step.

Scope.
* Generic: any field `α` of characteristic zero; expressions are built from atoms, the numerals
  `0`, `1`, `k` (also as casts of natural numerals), negation, `+`, `−`, `·`, powers with
  closed natural exponents, inverses of numerals `k⁻¹` and divisions `a / k` by numerals `k ≥ 2`
  (`FExpr`), read in `α` by `FExpr.denote`; at most `1024` atoms (`PolyIdentity.primes`). When a
  quotient by a non-numeral, an inverse of a product, quotient, power or negation, or an inverse
  of a closed numeral expression (`(5 - 1)⁻¹`) occurs, the goal is rewritten in one pass with
  `div_eq_mul_inv`, `mul_inv`, `inv_pow`, `inv_inv`, `inv_neg`, `inv_one` (inverses of
  monomials, as `ring` reads them) and the simproc `closedInv` (the closed inverses evaluated by
  `Mathlib.Meta.NormNum.eval`). Any other subterm (an inverse of an atom, a cast, a function
  application) is an atom; atoms are identified up to reducible definitional equality, as in
  `ring`, the test being run against the atoms of the same skeleton (`PolyIdentity.skelKey`)
  and, if the check then fails, against all atoms. Exact identities only.
* Data: a value `(p, d)` (`RPoly`) stands for `p / (d + 1)`, so denominators are positive by
  construction; the kernel computes their products, quotients and greatest common divisors with
  its arbitrary-precision arithmetic (`Nat.mul`, `Nat.div`, `Nat.gcd`).
* Kernel cost: as in `PolyIdentity`, the sums are balanced (`rpairs`, `rsumRounds`), so that the
  nesting of the reduced terms stays logarithmic in the number of summands, and summands with
  equal denominators (all of them, for integer identities) are merged without rescaling.
* The axioms of the soundness proof are those of Mathlib's fields (`propext`, `Classical.choice`,
  `Quot.sound`); the check itself is evaluated by the kernel, without `native_decide`.

Source: the reflection pattern and the sparse polynomials of
`PowerLib/Dynamics/PolyIdentity.lean` (`eq_of_check`, `eval_merge`, `eval_scale`, `eval_mul`,
`eval_pow`, the balanced rounds `pairs`, `sumRounds` and their soundness `eval_sumRounds`); exact
division of natural-number casts (`Nat.cast_div`).

Results.
* Expressions: `FExpr`, `FExpr.denote`, `varsLtK`, `varsLt`.
* Rational values (`RPoly`) and their value `rval`: `rmul`, `rpow`, `rsgn`, `rinv`, `rdiv`,
  `scaleN`, `radd`, `rpairs`, `rsumRounds`, `rsum`; `rval_rmul`, `rval_rpow`, `rval_rsgn`,
  `rval_rinv`, `rval_rdiv`, `rval_radd` (the sum of two values over their common denominator),
  **`rval_rsum`** (the balanced sum of a list is the sum of the values), and the nonvanishing of
  the codes of the numerators (`pos_rsum` and the other `pos_*`).
* The flattening `toTerms`; **`rvalSum_toTerms`** (the summands have the value of the
  expression).
* The check `check` (variables below `n ≤ 1024`, empty numerator of the normal form of `a − b`)
  and **`eq_of_check`**: a passed check proves `a.denote ctx = b.denote ctx` in every field of
  characteristic zero.
* The tactic `poly_field`: reification of `lhs = rhs` over its atoms (`reify`, `reifyGoal`), the
  rewriting pass (`closedInv`) and `decide +kernel` on `check` (`polyFieldClose`).

Corrections.
None: new generic infrastructure (rational numerals on top of `PolyIdentity`).

Family and connection conclusions.
* None: static algebra, a proof device for polynomial identities of model statements.
-/

namespace PowerLib.Dynamics.PolyIdentityField
open Lean.Grind.CommRing (Context)
open PowerLib.Dynamics.PolyIdentity (SPoly tick merge scale mul pow const sgn code primes
  AtomTable primes_length eval Pos eval_nil eval_cons mval_one mval_code code_ne_zero pos_nil
  pos_cons eval_scale pos_scale eval_merge pos_merge eval_mul pos_mul eval_pow pos_pow eval_const
  pos_const eval_sgn pos_sgn)

/-! ## Expressions -/

/-- Expressions of a field: atoms, numerals, ring operations, powers with literal exponents,
inverses of numerals and divisions by numerals. -/
inductive FExpr where
  | zero
  | one
  | num (k : ℕ)
  | var (i : ℕ)
  | neg (a : FExpr)
  | add (a b : FExpr)
  | sub (a b : FExpr)
  | mul (a b : FExpr)
  | pow (a : FExpr) (k : ℕ)
  | inv (k : ℕ)
  | div (a : FExpr) (k : ℕ)

/-- The value of an expression, the atom `i` being `ctx.get i`. -/
noncomputable def FExpr.denote {α : Type*} [Field α] (ctx : Context α) (e : FExpr) : α :=
  @FExpr.rec (fun _ => α) 0 1 (fun k => (k : α)) (fun i => ctx.get i) (fun _ a => -a)
    (fun _ _ a b => a + b) (fun _ _ a b => a - b) (fun _ _ a b => a * b) (fun _ k a => a ^ k)
    (fun k => (k : α)⁻¹) (fun _ k a => a / (k : α)) e

/-! ## Rational values -/

noncomputable section

/-- A rational value: `(p, d)` stands for `p / (d + 1)`. -/
abbrev RPoly := SPoly × ℕ

/-- Product. -/
def rmul (x y : RPoly) : RPoly := (mul x.1 y.1, Nat.pred (Nat.mul (Nat.succ x.2) (Nat.succ y.2)))

/-- Power. -/
def rpow (x : RPoly) (k : ℕ) : RPoly := (pow x.1 k, Nat.pred (Nat.pow (Nat.succ x.2) k))

/-- The sign `−1` (if `s`) applied to a value. -/
def rsgn (s : Bool) (x : RPoly) : RPoly := (sgn s x.1, x.2)

/-- The inverse of the numeral `k` (`0` for `k = 0`, as `0⁻¹ = 0`). -/
def rinv (k : ℕ) : RPoly := Bool.rec (const 1, Nat.pred k) ([], 0) (Nat.beq k 0)

/-- Division by the numeral `k` (`0` for `k = 0`, as `x / 0 = 0`). -/
def rdiv (x : RPoly) (k : ℕ) : RPoly :=
  Bool.rec (x.1, Nat.pred (Nat.mul (Nat.succ x.2) k)) ([], 0) (Nat.beq k 0)

/-- Product of a numerator with the natural number `k` (no copy for `k = 1`). -/
def scaleN (k : ℕ) (p : SPoly) : SPoly := Bool.rec (scale 1 (Int.ofNat k) p) p (Nat.beq k 1)

/-- Sum of two values: the numerators are merged when the denominators agree, and brought to the
denominator `a / gcd(a, b) · b` otherwise (`a`, `b` the denominators). -/
def radd (x y : RPoly) : RPoly :=
  Bool.rec
    (merge (scaleN (Nat.div (Nat.succ y.2) (Nat.gcd (Nat.succ x.2) (Nat.succ y.2))) x.1)
        (scaleN (Nat.div (Nat.succ x.2) (Nat.gcd (Nat.succ x.2) (Nat.succ y.2))) y.1),
      Nat.pred (Nat.mul (Nat.div (Nat.succ x.2) (Nat.gcd (Nat.succ x.2) (Nat.succ y.2)))
        (Nat.succ y.2)))
    (merge x.1 y.1, x.2) (Nat.beq x.2 y.2)

/-- One round of pairwise sums, with the pending unpaired element as the second argument. -/
def rpairs : List RPoly → Option RPoly → List RPoly :=
  @List.rec RPoly (fun _ => Option RPoly → List RPoly)
    (fun o => @Option.rec RPoly (fun _ => List RPoly) [] (fun p => [p]) o)
    (fun q _ ih o => @Option.rec RPoly (fun _ => List RPoly) (ih (some q))
      (fun p => radd p q :: ih none) o)

/-- `k` rounds of pairwise sums, then the sum of what is left. -/
def rsumRounds : ℕ → List RPoly → RPoly :=
  @Nat.rec (fun _ => List RPoly → RPoly) (fun l => l.foldr radd ([], 0))
    (fun _ ih l => @List.rec RPoly (fun _ => RPoly) ([], 0)
      (fun p l' _ => @List.rec RPoly (fun _ => RPoly) p (fun _ _ _ => tick (ih (rpairs l none)))
        l')
      l)

/-- The sum of a list of values (`64` rounds of pairwise sums). -/
def rsum (l : List RPoly) : RPoly := rsumRounds 64 l

/-- The summands of `±e` (sign `s`), prepended to `acc`: sums and differences are flattened,
every other node is normalized. -/
def toTerms (e : FExpr) : Bool → List RPoly → List RPoly :=
  @FExpr.rec (fun _ => Bool → List RPoly → List RPoly)
    (fun _ acc => acc)
    (fun s acc => (sgn s (const 1), 0) :: acc)
    (fun k s acc => (sgn s (const (Int.ofNat k)), 0) :: acc)
    (fun i s acc => (sgn s [(code i, 1)], 0) :: acc)
    (fun _ ih s acc => tick (ih (!s) acc))
    (fun _ _ iha ihb s acc => tick (iha s (ihb s acc)))
    (fun _ _ iha ihb s acc => tick (iha s (ihb (!s) acc)))
    (fun _ _ iha ihb s acc => rsgn s (rmul (rsum (iha false [])) (rsum (ihb false []))) :: acc)
    (fun _ k ih s acc => rsgn s (rpow (rsum (ih false [])) k) :: acc)
    (fun k s acc => rsgn s (rinv k) :: acc)
    (fun _ k ih s acc => rsgn s (rdiv (rsum (ih false [])) k) :: acc)
    e

/-- `varsLtK n e k`: every variable index of `e` is below `n`, and `k` (continuation form). -/
def varsLtK (n : ℕ) (e : FExpr) : Bool → Bool :=
  @FExpr.rec (fun _ => Bool → Bool) (fun k => k) (fun k => k) (fun _ k => k)
    (fun i k => Bool.rec false (tick k) (Nat.blt i n)) (fun _ ih k => tick (ih k))
    (fun _ _ iha ihb k => tick (iha (ihb k))) (fun _ _ iha ihb k => tick (iha (ihb k)))
    (fun _ _ iha ihb k => tick (iha (ihb k))) (fun _ _ ih k => tick (ih k)) (fun _ k => k)
    (fun _ _ ih k => tick (ih k)) e

/-- Every variable index is below `n`. -/
def varsLt (n : ℕ) (e : FExpr) : Bool := varsLtK n e true

/-- The check: `n` at most the number of codes (`1024`), all variable indices below `n`, and the
numerator of the normal form of `a − b` is empty. -/
def check (n : ℕ) (a b : FExpr) : Bool :=
  Nat.ble n 1024 && varsLt n a && varsLt n b &&
    (rsum (toTerms (.sub a b) false [])).1.isEmpty

end

/-! ## Soundness -/

section Soundness

variable {α : Type*} [Field α] [CharZero α]

/-- The value of a rational value: numerator over denominator. -/
noncomputable def rval (ctx : Context α) (n : ℕ) (r : RPoly) : α :=
  eval ctx n r.1 / ((r.2 : α) + 1)

/-- The value of a list of rational values: the sum of their values. -/
noncomputable def rvalSum (ctx : Context α) (n : ℕ) (l : List RPoly) : α :=
  (l.map (rval ctx n)).sum

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem cast_pred_add_one {D : ℕ} (hD : D ≠ 0) :
    (((D - 1 : ℕ) : α) + 1) = D := by
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hD), Nat.cast_one, sub_add_cancel]

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem rvalSum_cons (ctx : Context α) (n : ℕ) (r : RPoly)
    (l : List RPoly) : rvalSum ctx n (r :: l) = rval ctx n r + rvalSum ctx n l := by
  simp [rvalSum]

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem rvalSum_nil (ctx : Context α) (n : ℕ) :
    rvalSum ctx n [] = 0 := rfl

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem rval_rmul (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) {x y : RPoly} (hx : Pos x.1) (hy : Pos y.1) :
    rval ctx n (rmul x y) = rval ctx n x * rval ctx n y := by
  have hD : (x.2 + 1) * (y.2 + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
  show eval ctx n (mul x.1 y.1) / ((((x.2 + 1) * (y.2 + 1) - 1 : ℕ) : α) + 1) = _
  unfold rval
  rw [eval_mul ctx hn hx hy, cast_pred_add_one hD, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
    Nat.cast_one, div_mul_div_comm]

@[tmio T, powerlib_foundation] theorem pos_rmul {x y : RPoly} (hx : Pos x.1) (hy : Pos y.1) :
    Pos (rmul x y).1 :=
  pos_mul hx hy

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem rval_rpow (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) {x : RPoly} (hx : Pos x.1) (k : ℕ) :
    rval ctx n (rpow x k) = rval ctx n x ^ k := by
  have hD : (x.2 + 1) ^ k ≠ 0 := pow_ne_zero k (Nat.succ_ne_zero _)
  show eval ctx n (pow x.1 k) / ((((x.2 + 1) ^ k - 1 : ℕ) : α) + 1) = _
  unfold rval
  rw [eval_pow ctx hn hx, cast_pred_add_one hD, div_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

@[tmio T, powerlib_foundation] theorem pos_rpow {x : RPoly} (hx : Pos x.1) (k : ℕ) :
    Pos (rpow x k).1 :=
  pos_pow hx k

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem rval_rsgn (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) (s : Bool) {x : RPoly} (hx : Pos x.1) :
    rval ctx n (rsgn s x) = (if s then -1 else 1) * rval ctx n x := by
  unfold rval rsgn
  rw [eval_sgn ctx hn s hx, mul_div_assoc]

@[tmio T, powerlib_foundation] theorem pos_rsgn (s : Bool) {x : RPoly} (hx : Pos x.1) :
    Pos (rsgn s x).1 :=
  pos_sgn s hx

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem rval_rinv (ctx : Context α) (n k : ℕ) :
    rval ctx n (rinv k) = (k : α)⁻¹ := by
  unfold rinv
  cases h : Nat.beq k 0
  · have hk : k ≠ 0 := fun h0 => by rw [h0] at h; exact absurd h (by decide)
    show eval ctx n (const 1) / (((k - 1 : ℕ) : α) + 1) = _
    rw [eval_const, cast_pred_add_one hk, Int.cast_one, one_div]
  · rw [Nat.eq_of_beq_eq_true h]
    show eval ctx n [] / (((0 : ℕ) : α) + 1) = _
    simp [eval_nil]

@[tmio T, powerlib_foundation] theorem pos_rinv (k : ℕ) : Pos (rinv k).1 := by
  unfold rinv
  cases Nat.beq k 0
  exacts [pos_const 1, pos_nil]

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem rval_rdiv (ctx : Context α) (n : ℕ) (x : RPoly)
    (k : ℕ) : rval ctx n (rdiv x k) = rval ctx n x / (k : α) := by
  unfold rdiv
  cases h : Nat.beq k 0
  · have hk : k ≠ 0 := fun h0 => by rw [h0] at h; exact absurd h (by decide)
    have hD : (x.2 + 1) * k ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero _) hk
    show eval ctx n x.1 / ((((x.2 + 1) * k - 1 : ℕ) : α) + 1) = _
    rw [cast_pred_add_one hD, rval, div_div, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  · rw [Nat.eq_of_beq_eq_true h]
    show eval ctx n [] / (((0 : ℕ) : α) + 1) = _
    simp [eval_nil]

@[tmio T, powerlib_foundation] theorem pos_rdiv {x : RPoly} (hx : Pos x.1) (k : ℕ) :
    Pos (rdiv x k).1 := by
  unfold rdiv
  cases Nat.beq k 0
  exacts [hx, pos_nil]

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem eval_scaleN (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) (k : ℕ) {p : SPoly} (hp : Pos p) :
    eval ctx n (scaleN k p) = (k : α) * eval ctx n p := by
  unfold scaleN
  cases h : Nat.beq k 1
  · show eval ctx n (scale 1 (Int.ofNat k) p) = _
    rw [eval_scale ctx _ hn one_ne_zero hp, mval_one, mul_one, Int.ofNat_eq_natCast,
      Int.cast_natCast]
  · show eval ctx n p = _
    rw [Nat.eq_of_beq_eq_true h, Nat.cast_one, one_mul]

@[tmio T, powerlib_foundation] theorem pos_scaleN (k : ℕ) {p : SPoly} (hp : Pos p) :
    Pos (scaleN k p) := by
  unfold scaleN
  cases Nat.beq k 1
  exacts [pos_scale _ one_ne_zero hp, hp]

/-- **The sum of two values is the sum of their values.** -/
@[tmio T, powerlib_foundation] theorem rval_radd (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) {x y : RPoly} (hx : Pos x.1) (hy : Pos y.1) :
    rval ctx n (radd x y) = rval ctx n x + rval ctx n y := by
  unfold radd
  cases h : Nat.beq x.2 y.2
  · have hg : Nat.gcd (x.2 + 1) (y.2 + 1) ≠ 0 := Nat.gcd_ne_zero_left (Nat.succ_ne_zero _)
    have hga := Nat.gcd_dvd_left (x.2 + 1) (y.2 + 1)
    have hgb := Nat.gcd_dvd_right (x.2 + 1) (y.2 + 1)
    have hq : (x.2 + 1) / Nat.gcd (x.2 + 1) (y.2 + 1) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hga) (Nat.pos_of_ne_zero hg)).ne'
    have hD : (x.2 + 1) / Nat.gcd (x.2 + 1) (y.2 + 1) * (y.2 + 1) ≠ 0 :=
      Nat.mul_ne_zero hq (Nat.succ_ne_zero _)
    have hgα : (Nat.gcd (x.2 + 1) (y.2 + 1) : α) ≠ 0 := by exact_mod_cast hg
    have hxα : ((x.2 : α) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero x.2
    have hyα : ((y.2 : α) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero y.2
    show eval ctx n (merge (scaleN ((y.2 + 1) / Nat.gcd (x.2 + 1) (y.2 + 1)) x.1)
        (scaleN ((x.2 + 1) / Nat.gcd (x.2 + 1) (y.2 + 1)) y.1)) /
        ((((x.2 + 1) / Nat.gcd (x.2 + 1) (y.2 + 1) * (y.2 + 1) - 1 : ℕ) : α) + 1) = _
    rw [eval_merge, eval_scaleN ctx hn _ hx, eval_scaleN ctx hn _ hy, cast_pred_add_one hD,
      Nat.cast_mul, Nat.cast_div hga hgα, Nat.cast_div hgb hgα]
    unfold rval
    push_cast
    rw [div_add_div _ _ hxα hyα, div_eq_div_iff (mul_ne_zero (div_ne_zero hxα hgα) hyα)
      (mul_ne_zero hxα hyα)]
    ring
  · have hxy : x.2 = y.2 := Nat.eq_of_beq_eq_true h
    show eval ctx n (merge x.1 y.1) / ((x.2 : α) + 1) =
      eval ctx n x.1 / ((x.2 : α) + 1) + eval ctx n y.1 / ((y.2 : α) + 1)
    rw [eval_merge, add_div, hxy]

@[tmio T, powerlib_foundation] theorem pos_radd {x y : RPoly} (hx : Pos x.1) (hy : Pos y.1) :
    Pos (radd x y).1 := by
  unfold radd
  cases Nat.beq x.2 y.2
  exacts [pos_merge (pos_scaleN _ hx) (pos_scaleN _ hy), pos_merge hx hy]

@[tmio T, powerlib_foundation] theorem rvalSum_rpairs (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) (l : List RPoly) (o : Option RPoly) (hl : ∀ r ∈ l, Pos r.1)
    (ho : ∀ p, o = some p → Pos p.1) :
    rvalSum ctx n (rpairs l o) = o.elim 0 (rval ctx n) + rvalSum ctx n l := by
  induction l generalizing o with
  | nil => cases o <;> simp [rpairs, rvalSum]
  | cons q l ih =>
    have hq := hl q List.mem_cons_self
    have hl' : ∀ r ∈ l, Pos r.1 := fun r hr => hl r (List.mem_cons_of_mem _ hr)
    cases o with
    | none =>
      show rvalSum ctx n (rpairs l (some q)) = _
      rw [ih _ hl' (fun p h => by cases h; exact hq), rvalSum_cons]; simp
    | some p =>
      show rvalSum ctx n (radd p q :: rpairs l none) = _
      rw [rvalSum_cons, ih _ hl' (fun _ h => by cases h), rval_radd ctx hn (ho p rfl) hq,
        rvalSum_cons]
      simp only [Option.elim]
      ring

@[tmio T, powerlib_foundation] theorem allPos_rpairs {l : List RPoly} {o : Option RPoly}
    (hl : ∀ r ∈ l, Pos r.1) (ho : ∀ p, o = some p → Pos p.1) : ∀ r ∈ rpairs l o, Pos r.1 := by
  induction l generalizing o with
  | nil =>
    cases o with
    | none => exact fun _ h => by simp [rpairs] at h
    | some p =>
      intro r hr
      have hr' : r ∈ [p] := hr
      rw [List.mem_singleton.mp hr']
      exact ho p rfl
  | cons q l ih =>
    have hq := hl q List.mem_cons_self
    have hl' : ∀ r ∈ l, Pos r.1 := fun r hr => hl r (List.mem_cons_of_mem _ hr)
    cases o with
    | none => exact ih hl' (fun p h => by cases h; exact hq)
    | some p =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact pos_radd (ho p rfl) hq
      · exact ih hl' (fun _ h => by cases h) r hr

@[tmio T, powerlib_foundation] theorem rval_foldr (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) {l : List RPoly} (hl : ∀ r ∈ l, Pos r.1) :
    rval ctx n (l.foldr radd ([], 0)) = rvalSum ctx n l ∧ Pos (l.foldr radd ([], 0)).1 := by
  induction l with
  | nil => exact ⟨by simp [rval, rvalSum, eval_nil], pos_nil⟩
  | cons r l ih =>
    have hr := hl r List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    rw [List.foldr_cons, rval_radd ctx hn hr h2, h1, rvalSum_cons]
    exact ⟨rfl, pos_radd hr h2⟩

@[tmio T, powerlib_foundation] theorem rval_rsumRounds (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) (k : ℕ) {l : List RPoly} (hl : ∀ r ∈ l, Pos r.1) :
    rval ctx n (rsumRounds k l) = rvalSum ctx n l ∧ Pos (rsumRounds k l).1 := by
  induction k generalizing l with
  | zero => exact rval_foldr ctx hn hl
  | succ k ih =>
    match l, hl with
    | [], _ => exact ⟨by simp [rsumRounds, rval, rvalSum, eval_nil], pos_nil⟩
    | [p], hl =>
      refine ⟨?_, hl p List.mem_cons_self⟩
      show rval ctx n p = _
      simp [rvalSum]
    | p :: q :: l, hl =>
      show rval ctx n (rsumRounds k (rpairs (p :: q :: l) none)) = _ ∧
        Pos (rsumRounds k (rpairs (p :: q :: l) none)).1
      obtain ⟨h1, h2⟩ := ih (allPos_rpairs (o := none) hl (fun _ h => by cases h))
      refine ⟨?_, h2⟩
      rw [h1, rvalSum_rpairs ctx hn _ none hl (fun _ h => by cases h)]
      simp

/-- **The sum of the values of a list** (pairwise rounds over common denominators). -/
@[tmio T, powerlib_foundation] theorem rval_rsum (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) {l : List RPoly} (hl : ∀ r ∈ l, Pos r.1) :
    rval ctx n (rsum l) = rvalSum ctx n l :=
  (rval_rsumRounds ctx hn 64 hl).1

@[tmio T, powerlib_foundation] theorem pos_rsum (l : List RPoly) (hl : ∀ r ∈ l, Pos r.1) :
    Pos (rsum l).1 :=
  (rval_rsumRounds (α := ℚ) (ctx := .leaf 0) (n := 0) (Nat.zero_le _) 64 hl).2

omit [CharZero α] in
@[tmio T, powerlib_foundation] theorem denote_var (ctx : Context α) (i : ℕ) :
    (FExpr.var i).denote ctx = ctx.get i := rfl

@[tmio T, powerlib_foundation] theorem varsLtK_eq (n : ℕ) (e : FExpr) (k : Bool) :
    varsLtK n e k = (varsLt n e && k) := by
  unfold varsLt
  induction e generalizing k with
  | var i =>
    show Bool.rec false (tick k) (Nat.blt i n) = (Bool.rec false (tick true) (Nat.blt i n) && k)
    cases Nat.blt i n <;> rfl
  | neg a ih => exact ih k
  | pow a _ ih => exact ih k
  | div a _ ih => exact ih k
  | add a b iha ihb =>
    show varsLtK n a (varsLtK n b k) = (varsLtK n a (varsLtK n b true) && k)
    rw [iha, ihb, iha (varsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | sub a b iha ihb =>
    show varsLtK n a (varsLtK n b k) = (varsLtK n a (varsLtK n b true) && k)
    rw [iha, ihb, iha (varsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | mul a b iha ihb =>
    show varsLtK n a (varsLtK n b k) = (varsLtK n a (varsLtK n b true) && k)
    rw [iha, ihb, iha (varsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | zero => exact (Bool.true_and k).symm
  | one => exact (Bool.true_and k).symm
  | num _ => exact (Bool.true_and k).symm
  | inv _ => exact (Bool.true_and k).symm

@[tmio T, powerlib_foundation] theorem varsLt_bin {n : ℕ} {a b : FExpr}
    {f : FExpr → FExpr → FExpr} (hf : ∀ k, varsLtK n (f a b) k = varsLtK n a (varsLtK n b k))
    (h : varsLt n (f a b) = true) : varsLt n a = true ∧ varsLt n b = true := by
  rw [varsLt, hf, varsLtK_eq] at h
  exact Bool.and_eq_true _ _ ▸ h

@[tmio T, powerlib_foundation] theorem allPos_toTerms (e : FExpr) (s : Bool)
    {acc : List RPoly} (hacc : ∀ r ∈ acc, Pos r.1) : ∀ r ∈ toTerms e s acc, Pos r.1 := by
  have nil : ∀ r ∈ ([] : List RPoly), Pos r.1 := fun _ h => by simp at h
  have cons : ∀ {r : RPoly} {l : List RPoly}, Pos r.1 → (∀ q ∈ l, Pos q.1) →
      ∀ q ∈ r :: l, Pos q.1 := fun hr hl q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    exacts [hr, hl q hq]
  induction e generalizing s acc with
  | zero => exact hacc
  | one => exact cons (pos_sgn s (pos_const 1)) hacc
  | num k => exact cons (pos_sgn s (pos_const _)) hacc
  | var i => exact cons (pos_sgn s (pos_cons (code_ne_zero i) pos_nil)) hacc
  | neg a ih => exact ih _ hacc
  | add a b iha ihb => exact iha _ (ihb _ hacc)
  | sub a b iha ihb => exact iha _ (ihb _ hacc)
  | mul a b iha ihb =>
    exact cons (pos_rsgn s (pos_rmul (pos_rsum _ (iha false nil)) (pos_rsum _ (ihb false nil))))
      hacc
  | pow a k ih => exact cons (pos_rsgn s (pos_rpow (pos_rsum _ (ih false nil)) k)) hacc
  | inv k => exact cons (pos_rsgn s (pos_rinv k)) hacc
  | div a k ih => exact cons (pos_rsgn s (pos_rdiv (pos_rsum _ (ih false nil)) k)) hacc

/-- **The summands have the value of the expression** (with the sign `s`). -/
@[tmio T, powerlib_foundation] theorem rvalSum_toTerms (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) (e : FExpr) (s : Bool) (acc : List RPoly)
    (hacc : ∀ r ∈ acc, Pos r.1) (he : varsLt n e = true) :
    rvalSum ctx n (toTerms e s acc) =
      (if s then -1 else 1) * e.denote ctx + rvalSum ctx n acc := by
  have nil : ∀ r ∈ ([] : List RPoly), Pos r.1 := fun _ h => by simp at h
  induction e generalizing s acc with
  | zero =>
    show rvalSum ctx n acc = _ * (0 : α) + _
    rw [mul_zero, zero_add]
  | one =>
    show rvalSum ctx n ((sgn s (const 1), 0) :: acc) = _ * (1 : α) + _
    rw [rvalSum_cons, rval, eval_sgn ctx hn s (pos_const 1), eval_const]
    simp
  | num k =>
    show rvalSum ctx n ((sgn s (const (Int.ofNat k)), 0) :: acc) = _ * (k : α) + _
    rw [rvalSum_cons, rval, eval_sgn ctx hn s (pos_const _), eval_const]
    simp
  | var i =>
    have hi : i < n := by
      have he' : Bool.rec false (tick true) (Nat.blt i n) = true := he
      cases h : Nat.blt i n
      · rw [h] at he'; exact absurd he' Bool.false_ne_true
      · exact Nat.blt_eq.mp h
    show rvalSum ctx n ((sgn s [(code i, 1)], 0) :: acc) = _
    rw [rvalSum_cons, rval, eval_sgn ctx hn s (pos_cons (code_ne_zero i) pos_nil), eval_cons,
      eval_nil, mval_code ctx hn hi, denote_var]
    simp
  | neg a ih =>
    show rvalSum ctx n (toTerms a (!s) acc) = _ * (-a.denote ctx) + _
    rw [ih _ acc hacc he]
    cases s <;> simp
  | add a b iha ihb =>
    have he' := varsLt_bin (f := FExpr.add) (fun _ => rfl) he
    show rvalSum ctx n (toTerms a s (toTerms b s acc)) = _ * (a.denote ctx + b.denote ctx) + _
    rw [iha s _ (allPos_toTerms b s hacc) he'.1, ihb s acc hacc he'.2]
    ring
  | sub a b iha ihb =>
    have he' := varsLt_bin (f := FExpr.sub) (fun _ => rfl) he
    show rvalSum ctx n (toTerms a s (toTerms b (!s) acc)) = _ * (a.denote ctx - b.denote ctx) + _
    rw [iha s _ (allPos_toTerms _ _ hacc) he'.1, ihb _ acc hacc he'.2]
    cases s <;> simp <;> ring
  | mul a b iha ihb =>
    have he' := varsLt_bin (f := FExpr.mul) (fun _ => rfl) he
    have ha := allPos_toTerms a false nil
    have hb := allPos_toTerms b false nil
    show rvalSum ctx n
      (rsgn s (rmul (rsum (toTerms a false [])) (rsum (toTerms b false []))) :: acc) =
        _ * (a.denote ctx * b.denote ctx) + _
    rw [rvalSum_cons, rval_rsgn ctx hn s (pos_rmul (pos_rsum _ ha) (pos_rsum _ hb)),
      rval_rmul ctx hn (pos_rsum _ ha) (pos_rsum _ hb), rval_rsum ctx hn ha, rval_rsum ctx hn hb,
      iha false [] nil he'.1, ihb false [] nil he'.2, rvalSum_nil]
    simp
  | pow a k ih =>
    have ha := allPos_toTerms a false nil
    show rvalSum ctx n (rsgn s (rpow (rsum (toTerms a false [])) k) :: acc) =
      _ * (a.denote ctx ^ k) + _
    rw [rvalSum_cons, rval_rsgn ctx hn s (pos_rpow (pos_rsum _ ha) k),
      rval_rpow ctx hn (pos_rsum _ ha), rval_rsum ctx hn ha, ih false [] nil he, rvalSum_nil]
    simp
  | inv k =>
    show rvalSum ctx n (rsgn s (rinv k) :: acc) = _ * (k : α)⁻¹ + _
    rw [rvalSum_cons, rval_rsgn ctx hn s (pos_rinv k), rval_rinv]
  | div a k ih =>
    have ha := allPos_toTerms a false nil
    show rvalSum ctx n (rsgn s (rdiv (rsum (toTerms a false [])) k) :: acc) =
      _ * (a.denote ctx / (k : α)) + _
    rw [rvalSum_cons, rval_rsgn ctx hn s (pos_rdiv (pos_rsum _ ha) k), rval_rdiv,
      rval_rsum ctx hn ha, ih false [] nil he, rvalSum_nil]
    simp

/-- **Soundness of the check**: a passed check proves the identity in every field of
characteristic zero. -/
@[tmio T, powerlib_foundation] theorem eq_of_check (ctx : Context α) (n : ℕ) (a b : FExpr)
    (h : check n a b = true) : a.denote ctx = b.denote ctx := by
  simp only [check, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨hn, ha⟩, hb⟩, h0⟩ := h
  have hn' : n ≤ primes.length := primes_length ▸ Nat.ble_eq.mp hn
  have hab : varsLt n (.sub a b) = true := by
    show varsLtK n a (varsLtK n b true) = true
    rw [varsLtK_eq, show varsLtK n b true = varsLt n b from rfl, ha, hb]; rfl
  have nil : ∀ r ∈ ([] : List RPoly), Pos r.1 := fun _ h => by simp at h
  have h1 := rval_rsum ctx hn' (allPos_toTerms (.sub a b) false nil)
  rw [rvalSum_toTerms ctx hn' _ false [] nil hab, rval, h0, eval_nil, zero_div, rvalSum_nil]
    at h1
  have h2 : (FExpr.sub a b).denote ctx = 0 := by simpa using h1.symm
  exact sub_eq_zero.mp h2

end Soundness

/-! ## The tactic -/

section Tactic
open Lean Meta Elab Tactic

/-- The natural number `k` of a numeral `OfNat.ofNat k` of type `α`. -/
def numeral? (α : Lean.Expr) (e : Lean.Expr) : Option ℕ :=
  match e.consumeMData.getAppFnArgs with
  | (``OfNat.ofNat, #[t, n, _]) => if t == α then n.rawNatLit? else none
  | _ => none

/-- The state of a reification: the atom table (`PolyIdentity.AtomTable`), whether an inverse or
a quotient is to be taken apart by the rewriting pass of `poly_field`, and the closed numeral
expressions met under an inverse with whether `norm_num` evaluates them. -/
abbrev Atoms := AtomTable × Bool × Std.HashMap Lean.Expr Bool

/-- Is the inverse of `b` to be taken apart by the rewriting pass: a product, a quotient, a
power, a negation or an inverse? -/
def compound (b : Lean.Expr) : Bool :=
  match b.consumeMData.getAppFn with
  | .const n _ => n == ``HMul.hMul || n == ``HDiv.hDiv || n == ``HPow.hPow ||
      n == ``Neg.neg || n == ``Inv.inv || n == ``OfNat.ofNat
  | _ => false

/-- Reification of a field expression into `FExpr` (as a term) over the atoms of the state
(`AtomTable.index full`: syntactic equality first, then reducible definitional equality, as
`ring` does); metadata is ignored; exponents are closed natural-number expressions (`evalNat`);
casts of natural numerals are numerals. A quotient by a non-numeral, an inverse of a compound
expression or of a closed numeral expression that `norm_num` evaluates is an atom and marks the
goal for the rewriting pass. -/
partial def reify (full : Bool) (α : Lean.Expr) (e : Lean.Expr) :
    StateT Atoms MetaM Lean.Expr := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[t, _, _, _, a, b]) => if t == α then bin ``FExpr.add a b else atom e
  | (``HSub.hSub, #[t, _, _, _, a, b]) => if t == α then bin ``FExpr.sub a b else atom e
  | (``HMul.hMul, #[t, _, _, _, a, b]) => if t == α then bin ``FExpr.mul a b else atom e
  | (``HDiv.hDiv, #[t, _, _, _, a, b]) =>
    match numeral? α b with
    | some k =>
      if t == α && 2 ≤ k then
        return mkApp2 (mkConst ``FExpr.div) (← reify full α a) (mkRawNatLit k)
      else inverted e
    | none => if t == α then inverted e else atom e
  | (``Inv.inv, #[t, _, b]) =>
    match numeral? α b with
    | some k =>
      if t == α && 2 ≤ k then
        return mkApp (mkConst ``FExpr.inv) (mkRawNatLit k)
      else inverted e
    | none =>
      if t == α then
        if compound b || (← closedEval b) then inverted e else atom e
      else atom e
  | (``Neg.neg, #[t, _, a]) =>
    if t == α then return mkApp (mkConst ``FExpr.neg) (← reify full α a) else atom e
  | (``HPow.hPow, #[t, β, _, _, a, k]) =>
    if t == α && (← whnfR β).isConstOf ``Nat then
      match ← (evalNat (← instantiateMVars k)).run with
      | some k => return mkApp2 (mkConst ``FExpr.pow) (← reify full α a) (mkRawNatLit k)
      | none => atom e
    else atom e
  | (``OfNat.ofNat, #[t, n, _]) =>
    match n.rawNatLit? with
    | some 0 => if t == α then return mkConst ``FExpr.zero else atom e
    | some 1 => if t == α then return mkConst ``FExpr.one else atom e
    | some k => if t == α then return mkApp (mkConst ``FExpr.num) (mkRawNatLit k) else atom e
    | none => atom e
  | (``Nat.cast, #[t, _, n]) =>
    match (← instantiateMVars n).nat? with
    | some k => if t == α then return mkApp (mkConst ``FExpr.num) (mkRawNatLit k) else atom e
    | none => atom e
  | _ => atom e
where
  bin (c : Name) (a b : Lean.Expr) : StateT Atoms MetaM Lean.Expr := do
    return mkApp2 (mkConst c) (← reify full α a) (← reify full α b)
  inverted (e : Lean.Expr) : StateT Atoms MetaM Lean.Expr := do
    modify fun (tab, _, c) => (tab, true, c)
    atom e
  closedEval (b : Lean.Expr) : StateT Atoms MetaM Bool := do
    if b.hasFVar || b.hasMVar then return false
    if let some v := (← get).2.2[b]? then return v
    let r : Option Simp.Result ←
      try some <$> Mathlib.Meta.NormNum.eval b catch _ => pure none
    let v := (r.bind (·.proof?)).isSome
    modify fun (tab, o, c) => (tab, o, c.insert b v)
    return v
  atom (e : Lean.Expr) : StateT Atoms MetaM Lean.Expr := do
    let (tab, o, c) ← get
    let (i, tab) ← (AtomTable.index full e).run tab
    set (tab, o, c)
    return mkApp (mkConst ``FExpr.var) (mkRawNatLit i)

/-- The reification of the goal `lhs = rhs`: the type, `lhs`, the two terms, the atoms, and
whether an inverse or a quotient is to be taken apart by the rewriting pass. -/
def reifyGoal (full : Bool) (g : MVarId) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Array Lean.Expr × Bool) := do
  let t ← instantiateMVars (← whnfR (← g.getType))
  let some (α, lhs, rhs) := t.eq? | throwError "poly_field: the goal is not an equality"
  let ((a, b), (tab, o, _)) ←
    (do return (← reify full α lhs, ← reify full α rhs)).run ({}, false, {})
  return (α, lhs, a, b, tab.atoms, o)

/-- The inverse `b⁻¹` of a closed numeral expression `b` (not a numeral), evaluated by `norm_num`
(`Mathlib.Meta.NormNum.eval`), for the rewriting pass of `poly_field`. -/
simproc_decl closedInv (Inv.inv _) := fun e => do
  let_expr Inv.inv _ _ b := e | return .continue
  if b.hasFVar || b.hasMVar || (numeral? (← inferType e) b).isSome then return .continue
  let r : Option Simp.Result ←
    try some <$> Mathlib.Meta.NormNum.eval e catch _ => pure none
  match r with
  | some r => if r.expr == e then return .continue else return .done r
  | none => return .continue

/-- State the check for the reified goal `r` (`eq_of_check`) and run it with `decide +kernel`. -/
def polyFieldClose (r : Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Array Lean.Expr × Bool) :
    TacticM Unit := withMainContext do
  let (α, lhs, a, b, atoms, _) := r
  let g ← getMainGoal
  let u ← getDecLevel α
  let instF ← synthInstance (mkApp (mkConst ``Field [u]) α)
  let .forallE _ cty _ _ ← whnf (← inferType (mkApp2 (mkConst ``eq_of_check [u]) α instF))
    | throwError "poly_field: unexpected type of eq_of_check"
  let instC ← synthInstance cty
  let ctx ← if h : 0 < atoms.size then RArray.toExpr α id (RArray.ofArray atoms h)
    else pure (mkApp2 (mkConst ``Lean.RArray.leaf [u]) α lhs)
  let n := mkRawNatLit atoms.size
  let hty ← mkEq (mkApp3 (mkConst ``check) n a b) (mkConst ``Bool.true)
  let hmv ← mkFreshExprMVar hty
  g.assign (mkAppN (mkConst ``eq_of_check [u]) #[α, instF, instC, ctx, n, a, b, hmv])
  replaceMainGoal [hmv.mvarId!]
  try evalTactic (← `(tactic| decide +kernel))
  catch _ =>
    throwError "poly_field: the numerator of lhs − rhs is not zero, over the {atoms.size} \
      atoms {atoms.toList.take 40}"

/-- `poly_field` closes a goal `lhs = rhs` in a field of characteristic zero that is a
polynomial identity with rational numeral coefficients in its atoms: the two sides are reified,
and the numerator of the normal form of `lhs − rhs` is computed and found empty by the kernel
(`decide +kernel` on `check`); soundness is `eq_of_check`. When a quotient by a non-numeral, an
inverse of a compound expression or an inverse of a closed numeral expression occurs, the goal is
first rewritten in one pass with `div_eq_mul_inv`, `mul_inv`, `inv_pow`, `inv_inv`, `inv_neg`,
`inv_one` (as `ring` reads inverses of monomials) and the simproc `closedInv` (closed numeral
expressions under inverses evaluated by `norm_num`); the remaining inverses are atoms. A goal
without quotients, inverses and casts of numerals is first given to the integer check of
`PolyIdentity` (`polyRflCore`, as `poly_rfl`), which needs no denominators. Atoms are first
matched within their skeletons (`AtomTable.index`); if the check fails, the goal is reified
again with every atom as a candidate. -/
elab "poly_field" : tactic => do
  let mut r ← withMainContext do reifyGoal false (← getMainGoal)
  -- at most three rewriting passes (a pass can expose a further compound inverse)
  for _ in [0:3] do
    if !r.2.2.2.2.2 then break
    try evalTactic (← `(tactic|
      simp only [div_eq_mul_inv, mul_inv, ← inv_pow, inv_inv, inv_neg, inv_one, closedInv]))
    catch _ => pure ()
    if (← getGoals).isEmpty then return
    r ← withMainContext do reifyGoal false (← getMainGoal)
  let s ← saveState
  -- without quotients, inverses and casts, the integer check of `PolyIdentity` (`poly_rfl`)
  let (_, _, a, b, _, _) := r
  let rational (e : Lean.Expr) : Bool :=
    (e.find? fun t => t.isConstOf ``FExpr.inv || t.isConstOf ``FExpr.div).isSome
  let cast := ((← withMainContext getMainTarget).find? (·.isAppOfArity ``Nat.cast 3)).isSome
  if !rational a && !rational b && !cast then
    try
      PolyIdentity.polyRflCore false
      return
    catch _ => s.restore
  try polyFieldClose r
  catch _ =>
    s.restore
    polyFieldClose (← withMainContext do reifyGoal true (← getMainGoal))

end Tactic

end PowerLib.Dynamics.PolyIdentityField
