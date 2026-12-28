import AdS5CFT4.Perturbative.TextureBond
import AdS5CFT4.Perturbative.CircularStringEnergy

/-! # Cyclic, equal-charge projected spin texture at finite length

On L=2(k+1) sites, q=e^{4πim/L}, and the weight of a down-spin subset s is
∏ q^j. Shifting every spin once multiplies it by q^(k+1)=1, so the state is
already in the single-trace zero-momentum sector, including at the seam.
The exact planar nearest-neighbor expectation is L²/(L−1) sin²(2πm/L).
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Texture
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
abbrev L (k : ℕ) := 2*k+2
def θ (k : ℕ) (m : ℤ) : ℝ := Real.pi*m/(k+1)
def twist (k : ℕ) (m : ℤ) : ℂ := Complex.exp (((2*θ k m:ℝ):ℂ)*I)
def character (k : ℕ) (m : ℤ) (i : Fin (L k)) := twist k m ^ (i:ℕ)

theorem twist_half (k : ℕ) (m : ℤ) : twist k m^(k+1)=1 := by
  rw [twist,←Complex.exp_natCast_mul]
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  unfold θ
  push_cast
  have n : (k:ℂ)+1≠0 := by exact_mod_cast k.succ_ne_zero
  field_simp

theorem twist_length (k : ℕ) (m : ℤ) : twist k m^(L k)=1 := by
  rw [show L k=(k+1)*2 by unfold L;omega,pow_mul,twist_half,one_pow]

theorem twist_unit (k : ℕ) (m : ℤ) : conj (twist k m)*twist k m=1 := by
  simp only [twist,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [show (((2*θ k m:ℝ):ℂ)* -I+((2*θ k m:ℝ):ℂ)*I)=0 by ring,Complex.exp_zero]

theorem character_unit (k : ℕ) (m : ℤ) (i : Fin (L k)) :
    conj (character k m i)*character k m i=1 := by
  simp [character,←mul_pow,twist_unit]

theorem successive (k : ℕ) (m : ℤ) (i : Fin (L k)) :
    character k m (finRotate (L k) i)=twist k m*character k m i := by
  change twist k m^(finRotate ((2*k+1)+1) i).val=twist k m*twist k m^i.val
  rw [coe_finRotate]
  by_cases z : i=Fin.last (2*k+1)
  · simp only [z,ite_true,pow_zero,Fin.val_last]
    simpa [L,pow_succ,mul_comm] using (twist_length k m).symm
  · simp [z,pow_succ,mul_comm]

theorem distinct_next (k : ℕ) (i : Fin (L k)) : i ≠ finRotate (L k) i := by
  intro e
  have h:=congrArg Fin.val e
  change i.val=(finRotate ((2*k+1)+1) i).val at h
  rw [coe_finRotate] at h
  split at h
  next q=>simp [q] at h
  next _=>omega

theorem cyclic_projection (k : ℕ) (m : ℤ) (s : Finset (Fin (L k))) (h : s.card=k+1) :
    amp (character k m) (s.map (finRotate (L k)).toEmbedding)=amp (character k m) s := by
  simp only [amp,Finset.prod_map,Equiv.coe_toEmbedding,successive,Finset.prod_mul_distrib,
    Finset.prod_const,h,twist_half,one_mul]

def avg (k : ℕ) (m : ℤ) : ℂ :=
  (∑ i : Fin (L k),localGram (character k m) i (finRotate (L k) i) (k+1)) /
   ∑ s ∈ slice (Fin (L k)) (k+1),conj (amp (character k m) s)*amp (character k m) s

theorem binomial_pair (k : ℕ) : ((L k)*(L k-1))*((L k-2).choose k)=
    ((L k).choose (k+1))*(k+1)^2 := by
  have a:=Nat.add_one_mul_choose_eq (2*k) k
  have b:=Nat.choose_mul_succ_eq (2*k+1) (k+1)
  rw [show 2*k+1+1-(k+1)=k+1 by omega] at b
  simp only [L,Nat.add_sub_cancel,Nat.add_sub_cancel_right,show 2*k+2-1=2*k+1 by omega]
  nlinarith only [a,b,congrArg (fun x=>x*(2*k+2)) a,congrArg (fun x=>x*(k+1)) b]

theorem twist_energy (k : ℕ) (m : ℤ) :
    2-twist k m-(twist k m)⁻¹=((4*Real.sin (θ k m)^2:ℝ):ℂ) := by
  rw [twist,←Complex.exp_neg,←neg_mul,←Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,
    Real.cos_two_mul_eq_one_sub]
  push_cast;ring

theorem measured_texture (k : ℕ) (m : ℤ) :
    avg k m = (((L k:ℝ)^2/((L k:ℝ)-1)*Real.sin (θ k m)^2:ℝ):ℂ) := by
  have ed (i : Fin (L k)) := exact_bond (character k m) (character_unit k m) k (distinct_next k i)
    (show twist k m≠0 from Complex.exp_ne_zero _) (successive k m i)
  unfold avg
  rw [gram_mass (character k m) (character_unit k m)]
  simp only [ed,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [twist_energy]
  have A : (L k).choose (k+1)≠0 := (Nat.choose_pos (by unfold L;omega)).ne'
  have a : (((L k).choose (k+1):ℕ):ℂ)≠0 := by exact_mod_cast A
  have H : (((L k):ℂ)*((L k:ℂ)-1))*((L k-2).choose k:ℂ)=
      ((L k).choose (k+1):ℂ)*((k:ℂ)+1)^2 := by
    have h:=congrArg ((↑):ℕ→ℂ) (binomial_pair k)
    push_cast [Nat.cast_sub (show 1≤L k by unfold L;omega)] at h
    simpa [L,Nat.cast_add,Nat.cast_mul] using h
  have l : (L k:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (show L k≠1 by unfold L;omega))
  have L2 : (L k:ℂ)=2*((k:ℂ)+1) := by simp [L];ring
  have h4 : 4*(((L k):ℂ)*((L k:ℂ)-1))*((L k-2).choose k:ℂ)=(L k:ℂ)^2*((L k).choose (k+1):ℂ) := by
    rw [L2] at H ⊢
    linear_combination 4*H
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [div_mul_eq_mul_div,div_eq_div_iff a l]
  linear_combination (Real.sin (θ k m):ℂ)^2*h4

end AdS5CFT4.Perturbative.Texture
#print axioms AdS5CFT4.Perturbative.Texture.cyclic_projection
#print axioms AdS5CFT4.Perturbative.Texture.measured_texture
