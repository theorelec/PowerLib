import PowerLib.TMIO.Generate

/-! # The TMIO chain generated from its seed

A `Seed` holds four complete lattices `T, M, I, O` (theories, models, implementations,
observations) and, per adjacent edge, one arbitrary-infimum preserving semantic map pointing back
to the earlier layer. The forward maps `l₁, l₂, l₃` are generated, never supplied.

Every composite of edges is again a seed edge, and the generated forward map of a composite is the
composite of the generated forward maps (`generate_uTO`). There is therefore no separate
cross-layer algorithm that could disagree with the layer-by-layer one.

Scope.
* Generic order theory: four arbitrary complete lattices and three semantic maps
  (`PowerLib/TMIO/Generate.lean`); no model and no semantics.

Source: the generation theorem of `PowerLib/TMIO/Generate.lean`.
-/

namespace PowerLib.TMIO

namespace Seed

variable {T M I O : Type*} [CompleteLattice T] [CompleteLattice M] [CompleteLattice I]
  [CompleteLattice O] (S : Seed T M I O)

/-- Generated forward map from theories to models. -/
def l₁ : LowerAdjoint S.u₁ := generate S.u₁

/-- Generated forward map from models to implementations. -/
def l₂ : LowerAdjoint S.u₂ := generate S.u₂

/-- Generated forward map from implementations to observations. -/
def l₃ : LowerAdjoint S.u₃ := generate S.u₃

/-- Composite semantic map from implementations back to theories. -/
def uTI : sInfHom I T := S.u₁.comp S.u₂

/-- Composite semantic map from observations back to models. -/
def uMO : sInfHom O M := S.u₂.comp S.u₃

/-- Whole-chain semantic map from observations back to theories. -/
def uTO : sInfHom O T := S.u₁.comp (S.u₂.comp S.u₃)

/-- Whole equals parts for the full chain. -/
@[tmio T, powerlib_foundation] theorem generate_uTO :
    connection% (⇑(generate S.uTO) = S.l₃ ∘ S.l₂ ∘ S.l₁) := by
  change ⇑(generate S.uTO) = S.l₃ ∘ S.l₂ ∘ S.l₁
  rw [uTO, generate_comp, generate_comp]
  rfl

/-- The whole-chain Galois connection. -/
@[tmio T, powerlib_foundation] theorem gc_whole :
    connection% (GaloisConnection (generate S.uTO) S.uTO) :=
  gc_generate S.uTO

/-- Monotone propagation: stronger theory data never yields weaker observation data. -/
@[tmio T, powerlib_foundation] theorem whole_monotone :
    connection% (Monotone (S.l₃ ∘ S.l₂ ∘ S.l₁)) := show Monotone (S.l₃ ∘ S.l₂ ∘ S.l₁) from
  (((gc_generate S.u₁).compose (gc_generate S.u₂)).compose (gc_generate S.u₃)).monotone_l

/-- The whole chain preserves arbitrary joins of theory data. -/
@[tmio T, powerlib_foundation] theorem whole_sSup (s : Set T) :
    connection% ((S.l₃ ∘ S.l₂ ∘ S.l₁) (sSup s) = sSup ((S.l₃ ∘ S.l₂ ∘ S.l₁) '' s)) := show (S.l₃ ∘ S.l₂ ∘ S.l₁) (sSup s) = sSup ((S.l₃ ∘ S.l₂ ∘ S.l₁) '' s) from
  (((gc_generate S.u₁).compose (gc_generate S.u₂)).compose
    (gc_generate S.u₃)).l_sSup_eq_sSup_image

end Seed

end PowerLib.TMIO
