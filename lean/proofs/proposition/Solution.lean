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
    (h : heRiordanValid D) : Coordinates ℓ :=
  ⟨D.1, D.2, h.1, h.2.1, h.2.2⟩

private theorem symbols_coordinates {ℓ : ℕ} (D : HeRiordanSymbols ℓ)
    (h : heRiordanValid D) : frozenSymbols (frozenCoordinates D h) = D := by
  cases D
  rfl

private theorem frozenSymbols_valid {ℓ : ℕ} (x : Coordinates ℓ) :
    heRiordanValid (frozenSymbols x) := by
  exact ⟨x.substitution_zero, x.substitution_linear, x.multiplier_unit⟩

private theorem frozenSubstitute_eq (F H : PowerSeries ℂ) (hf : F.constantCoeff = 0) :
    heRiordanSubstitute F H = H.subst F := by
  ext n
  rw [heRiordanSubstitute, coeff_mk, coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · simp only [smul_eq_mul]
  · intro j hj
    change _ ≠ 0 at hj
    by_contra h
    have hnj : n < j := by simpa using h
    have hX : (X : PowerSeries ℂ) ∣ F := X_dvd_iff.mpr hf
    have hd : (X : PowerSeries ℂ)^j ∣ F^j := pow_dvd_pow_of_dvd hX j
    apply hj
    change H.coeff j • (F ^ j).coeff n = 0
    rw [X_pow_dvd_iff.mp hd n hnj, smul_zero]

private theorem frozenSymbols_one {ℓ : ℕ} :
    frozenSymbols (1 : Coordinates ℓ) = heRiordanOne ℓ := by
  rfl

private theorem frozenSymbols_mul {ℓ : ℕ} (x y : Coordinates ℓ) :
    frozenSymbols (x * y) = heRiordanMul (frozenSymbols x) (frozenSymbols y) := by
  apply Prod.ext
  · exact (frozenSubstitute_eq x.substitution y.substitution x.substitution_zero).symm
  · funext r
    change x.multiplier r * (y.multiplier r).subst x.substitution =
      x.multiplier r * heRiordanSubstitute x.substitution (y.multiplier r)
    rw [frozenSubstitute_eq _ _ x.substitution_zero]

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
          rw [frozenSymbols_one, symbols_coordinates]
          exact hone
        map_mul' := by
          intro a b
          apply frozenSymbols_injective
          rw [frozenSymbols_mul, symbols_coordinates, symbols_coordinates, symbols_coordinates]
          exact hmul a b }
    refine ⟨encode.toMonoidHom.comp toCoordinates, encode.injective.comp ?_⟩
    intro a b hab
    have hs := congrArg frozenSymbols hab
    change frozenSymbols (frozenCoordinates (f a) (hvalid a)) =
      frozenSymbols (frozenCoordinates (f b) (hvalid b)) at hs
    apply hf
    simpa only [symbols_coordinates] using hs
  · rintro ⟨f, hf⟩
    let toCoordinates : H →* Coordinates ℓ := encode.symm.toMonoidHom.comp f
    refine ⟨fun a => frozenSymbols (toCoordinates a), ?_, ?_, ?_, ?_⟩
    · exact frozenSymbols_injective.comp (encode.symm.injective.comp hf)
    · intro a
      exact frozenSymbols_valid (toCoordinates a)
    · change frozenSymbols (toCoordinates 1) = heRiordanOne ℓ
      rw [map_one, frozenSymbols_one]
    · intro a b
      change frozenSymbols (toCoordinates (a * b)) =
        heRiordanMul (frozenSymbols (toCoordinates a)) (frozenSymbols (toCoordinates b))
      rw [map_mul, frozenSymbols_mul]

theorem wishpool_solution : wishpool_target_prop := by
  intro ℓ hℓ H _ _
  let : NeZero ℓ := ⟨by omega⟩
  exact frozenEmbedding_iff.trans ((RiordanPaper.question6_2 (ℓ := ℓ)).2.2.2.2 H)
