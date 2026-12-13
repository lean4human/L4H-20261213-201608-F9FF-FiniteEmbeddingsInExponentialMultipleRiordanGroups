-- trureturing-ref: 3b461d0bd2ce2178c3804e4a5ae7a24deeaac162
import Target
import D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo

open PowerSeries
open RiordanAverage (Coordinates)
open RiordanPaper RiordanInterleave

private def frozenSymbols {ℓ : ℕ} (x : Coordinates ℓ) : HeRiordanSymbols ℓ :=
  (x.substitution, x.multiplier)

private theorem frozenSymbols_injective {ℓ : ℕ} :
    Function.Injective (frozenSymbols (ℓ := ℓ)) := by
  intro x y h
  exact Coordinates.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private def frozenCoordinates {ℓ : ℕ} (D : HeRiordanSymbols ℓ)
    (h : heRiordanValid D) : Coordinates ℓ := by
  refine { substitution := D.1, multiplier := D.2, .. } <;>
    first
    | exact h.1
    | exact h.2.1
    | exact h.2.2
    | exact isUnit_iff_ne_zero.mpr h.2.1
    | exact ⟨h.1, h.2.1⟩

private theorem frozenSymbols_valid {ℓ : ℕ} (x : Coordinates ℓ) :
    heRiordanValid (frozenSymbols x) := by
  change x.substitution.constantCoeff = 0 ∧ x.substitution.coeff 1 ≠ 0 ∧
    ∀ r, (x.multiplier r).constantCoeff ≠ 0
  refine ⟨?_, ?_, x.multiplier_unit⟩
  all_goals
    cases x
    solve_by_elim [And.left, And.right, isUnit_iff_ne_zero.mp]

private theorem frozenSymbols_one {ℓ : ℕ} :
    frozenSymbols (1 : Coordinates ℓ) = heRiordanOne ℓ := by
  rfl

private theorem frozenSymbols_mul {ℓ : ℕ} (x y : Coordinates ℓ) :
    frozenSymbols (x * y) = heRiordanMul (frozenSymbols x) (frozenSymbols y) := by
  apply Prod.ext
  · change (x * y).substitution = heRiordanSubstitute x.substitution y.substitution
    first
    | rfl
    | apply PowerSeries.ext
      intro n
      simp [heRiordanSubstitute] <;> exact?
  · funext r
    change (x * y).multiplier r =
      x.multiplier r * heRiordanSubstitute x.substitution (y.multiplier r)
    first
    | rfl
    | apply PowerSeries.ext
      intro n
      simp [heRiordanSubstitute] <;> exact?

private theorem frozenEmbedding_iff {ℓ : ℕ} [NeZero ℓ] {H : Type*} [Group H] :
    heRiordanFiniteEmbedding (ℓ := ℓ) H ↔
      ∃ f : H →* ExponentialRaw ℓ, Function.Injective f := by
  let encode : Coordinates ℓ ≃* ExponentialRaw ℓ :=
    ExponentialRaw.coordinatesEquiv
  constructor
  · rintro ⟨f, hf, hvalid, hone, hmul⟩
    let toCoordinates : H →* Coordinates ℓ :=
      { toFun := fun a => frozenCoordinates (f a) (hvalid a)
        map_one' := by
          apply frozenSymbols_injective
          rw [frozenSymbols_one]
          exact hone
        map_mul' := by
          intro a b
          apply frozenSymbols_injective
          rw [frozenSymbols_mul]
          exact hmul a b }
    refine ⟨encode.toMonoidHom.comp toCoordinates, encode.injective.comp ?_⟩
    intro a b hab
    exact hf (congrArg frozenSymbols hab)
  · rintro ⟨f, hf⟩
    let toCoordinates : H →* Coordinates ℓ := encode.symm.toMonoidHom.comp f
    refine ⟨fun a => frozenSymbols (toCoordinates a), ?_, ?_, ?_, ?_⟩
    · exact frozenSymbols_injective.comp (encode.symm.injective.comp hf)
    · intro a
      exact frozenSymbols_valid (toCoordinates a)
    · rw [map_one, frozenSymbols_one]
    · intro a b
      rw [map_mul, frozenSymbols_mul]

theorem wishpool_solution : wishpool_target_prop := by
  intro ℓ hℓ H _ _
  letI : NeZero ℓ := ⟨by omega⟩
  exact frozenEmbedding_iff.trans ((RiordanPaper.question6_2 (ℓ := ℓ)).2.2.2.2 H)
