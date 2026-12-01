/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

open Matrix BigOperators Real
open scoped ComplexOrder

namespace PolarCodesChallenge

private lemma posSemidef_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) : (A * Aᴴ).PosSemidef := by
  simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ

def CQChannel.IsoEquiv {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (W₁ : CQChannel d₁) (W₂ : CQChannel d₂) : Prop :=
  ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ)
    (V₁ : Matrix γ d₁ ℂ) (V₂ : Matrix γ d₂ ℂ),
    V₁ᴴ * V₁ = 1 ∧ V₂ᴴ * V₂ = 1 ∧
    ∀ b : Bool, V₁ * (W₁.out b).mat * V₁ᴴ = V₂ * (W₂.out b).mat * V₂ᴴ

def CQChannel.ChannelEquiv {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (W₁ : CQChannel d₁) (W₂ : CQChannel d₂) : Prop :=
  ∃ (𝒩 : CPTPMap d₁ d₂) (ℳ : CPTPMap d₂ d₁),
    (∀ b : Bool, (𝒩.apply (W₁.out b)).mat = (W₂.out b).mat) ∧
    (∀ b : Bool, (ℳ.apply (W₂.out b)).mat = (W₁.out b).mat)

def bscChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : CQChannel Bool where
  out
    | false =>
      { mat := Matrix.diagonal (fun b ↦ if b = false then ((1 - p : ℝ) : ℂ) else (p : ℂ))
        posSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro b; cases b <;> simp only [↓reduceIte, Bool.true_eq_false] <;> exact_mod_cast (by linarith : (0 : ℝ) ≤ _)
        trace_one := by
          simp only [Matrix.trace_diagonal, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false]
          push_cast; ring }
    | true =>
      { mat := Matrix.diagonal (fun b ↦ if b = false then (p : ℂ) else ((1 - p : ℝ) : ℂ))
        posSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro b; cases b <;> simp only [↓reduceIte, Bool.true_eq_false] <;> exact_mod_cast (by linarith : (0 : ℝ) ≤ _)
        trace_one := by
          simp only [Matrix.trace_diagonal, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false]
          push_cast; ring }

def becChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : CQChannel (Fin 3) where
  out
    | false =>
      { mat := Matrix.diagonal (fun i : Fin 3 ↦ match i with | 0 => ((1 - ε : ℝ) : ℂ) | 1 => 0 | 2 => (ε : ℂ))
        posSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro i
          match i with
          | ⟨0, _⟩ => dsimp only; exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - ε)
          | ⟨1, _⟩ => exact le_rfl
          | ⟨2, _⟩ => dsimp only; exact_mod_cast hε0
        trace_one := by
          simp [Matrix.trace_diagonal, Fin.sum_univ_three] }
    | true =>
      { mat := Matrix.diagonal (fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => ((1 - ε : ℝ) : ℂ) | 2 => (ε : ℂ))
        posSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro i
          match i with
          | ⟨0, _⟩ => exact le_rfl
          | ⟨1, _⟩ => dsimp only; exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - ε)
          | ⟨2, _⟩ => dsimp only; exact_mod_cast hε0
        trace_one := by
          simp [Matrix.trace_diagonal, Fin.sum_univ_three] }

noncomputable def pureChannel (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : CQChannel Bool where
  out
    | false =>
      pureState (fun b ↦ if b = false then (Real.sqrt ((1 + f) / 2) : ℂ) else (Real.sqrt ((1 - f) / 2) : ℂ))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.true_eq_false, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (by linarith : 0 ≤ (1 + f) / 2), Real.sq_sqrt (by linarith : 0 ≤ (1 - f) / 2)]
          ring)
    | true =>
      pureState (fun b ↦ if b = false then (Real.sqrt ((1 + f) / 2) : ℂ) else -(Real.sqrt ((1 - f) / 2) : ℂ))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.true_eq_false, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (by linarith : 0 ≤ (1 + f) / 2), Real.sq_sqrt (by linarith : 0 ≤ (1 - f) / 2)]
          ring)

noncomputable def purificationalDual {d E : Type} [Fintype d] [DecidableEq d]
    [Fintype E] [DecidableEq E] (W : CQChannel d)
    (A₀ A₁ : Matrix d E ℂ)
    (hA₀ : A₀ * A₀ᴴ = (W.out false).mat)
    (hA₁ : A₁ * A₁ᴴ = (W.out true).mat) : CQChannel (Bool × E) :=
  let M₀ : Matrix (Bool × E) d ℂ :=
    Matrix.of fun p x ↦ ((Real.sqrt 2 : ℂ)⁻¹) * (if p.1 = false then A₀ᴴ p.2 x else A₁ᴴ p.2 x)
  let M₁ : Matrix (Bool × E) d ℂ :=
    Matrix.of fun p x ↦ ((Real.sqrt 2 : ℂ)⁻¹) * (if p.1 = false then A₀ᴴ p.2 x else -A₁ᴴ p.2 x)
  { out := fun b ↦
      match b with
      | false =>
        { mat := M₀ * M₀ᴴ
          posSemidef := posSemidef_mul_conjTranspose M₀
          trace_one := by
            rw [Matrix.trace_mul_comm]
            have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
              rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal,
                ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              push_cast; ring
            have hMM : M₀ᴴ * M₀ = (1 / 2 : ℂ) • (W.out false).mat + (1 / 2 : ℂ) • (W.out true).mat := by
              ext x y
              simp only [M₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
                Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false,
                Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
              rw [← hA₀, ← hA₁]
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
              rw [add_comm]
              congr 1
              · apply Finset.sum_congr rfl; intro e _
                calc star ((Real.sqrt 2 : ℂ)⁻¹) * star (star (A₀ x e)) * (((Real.sqrt 2 : ℂ)⁻¹) * star (A₀ y e))
                    = (((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹)) * (A₀ x e * star (A₀ y e)) := by simp; ring
                  _ = (1 / 2 : ℂ) * (A₀ x e * star (A₀ y e)) := by rw [hsq2]
              · apply Finset.sum_congr rfl; intro e _
                calc star ((Real.sqrt 2 : ℂ)⁻¹) * star (star (A₁ x e)) * (((Real.sqrt 2 : ℂ)⁻¹) * star (A₁ y e))
                    = (((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹)) * (A₁ x e * star (A₁ y e)) := by simp; ring
                  _ = (1 / 2 : ℂ) * (A₁ x e * star (A₁ y e)) := by rw [hsq2]
            rw [hMM, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
                (W.out false).trace_one, (W.out true).trace_one]
            simp [smul_eq_mul]; ring }
      | true =>
        { mat := M₁ * M₁ᴴ
          posSemidef := posSemidef_mul_conjTranspose M₁
          trace_one := by
            rw [Matrix.trace_mul_comm]
            have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
              rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal,
                ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              push_cast; ring
            have hMM : M₁ᴴ * M₁ = (1 / 2 : ℂ) • (W.out false).mat + (1 / 2 : ℂ) • (W.out true).mat := by
              ext x y
              simp only [M₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
                Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false,
                Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_neg]
              rw [← hA₀, ← hA₁]
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
              rw [add_comm]
              congr 1
              · apply Finset.sum_congr rfl; intro e _
                calc star ((Real.sqrt 2 : ℂ)⁻¹) * star (star (A₀ x e)) * (((Real.sqrt 2 : ℂ)⁻¹) * star (A₀ y e))
                    = (((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹)) * (A₀ x e * star (A₀ y e)) := by simp; ring
                  _ = (1 / 2 : ℂ) * (A₀ x e * star (A₀ y e)) := by rw [hsq2]
              · apply Finset.sum_congr rfl; intro e _
                calc star ((Real.sqrt 2 : ℂ)⁻¹) * -(star (star (A₁ x e))) * (((Real.sqrt 2 : ℂ)⁻¹) * -(star (A₁ y e)))
                    = (((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹)) * (A₁ x e * star (A₁ y e)) := by simp; ring
                  _ = (1 / 2 : ℂ) * (A₁ x e * star (A₁ y e)) := by rw [hsq2]
            rw [hMM, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
                (W.out false).trace_one, (W.out true).trace_one]
            simp [smul_eq_mul]; ring } }

end PolarCodesChallenge
