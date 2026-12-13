import Mathlib

open PowerSeries

universe u

abbrev HeRiordanSymbols (ℓ : ℕ) := PowerSeries ℂ × (Fin ℓ → PowerSeries ℂ)

def heRiordanValid {ℓ : ℕ} (D : HeRiordanSymbols ℓ) : Prop :=
  D.1.constantCoeff = 0 ∧ D.1.coeff 1 ≠ 0 ∧ ∀ r, (D.2 r).constantCoeff ≠ 0

noncomputable def heRiordanSubstitute (F H : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    (Finset.range (n + 1)).sum fun j => H.coeff j * (F ^ j).coeff n

noncomputable def heRiordanMul {ℓ : ℕ} (D E : HeRiordanSymbols ℓ) :
    HeRiordanSymbols ℓ :=
  (heRiordanSubstitute D.1 E.1, fun r => D.2 r * heRiordanSubstitute D.1 (E.2 r))

noncomputable def heRiordanOne (ℓ : ℕ) : HeRiordanSymbols ℓ :=
  (X, fun _ => 1)

def heRiordanFiniteEmbedding {ℓ : ℕ} (H : Type u) [Group H] : Prop :=
  ∃ f : H → HeRiordanSymbols ℓ, Function.Injective f ∧
    (∀ a, heRiordanValid (f a)) ∧ f 1 = heRiordanOne ℓ ∧
    ∀ a b, f (a * b) = heRiordanMul (f a) (f b)

/-- Finite groups embedding in the exponential multiple Riordan group over the complex numbers. -/
def wishpool_target_prop : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ →
    ∀ (H : Type u) [Group H] [Finite H],
      heRiordanFiniteEmbedding (ℓ := ℓ) H ↔
        (∀ a b : H, a * b = b * a) ∧ Group.rank H ≤ ℓ + 1
