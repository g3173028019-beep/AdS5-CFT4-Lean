import AdS5CFT4.Localization.RamifiedTorusFluxMeasured
import AdS5CFT4.Localization.RamifiedTorusModular
/-! # Actual measured self/anti-self-dual harmonic flux moments under S
The source-generated finite complex theta normalization is strictly
positive by true Poisson summation. The first moment transforms with
−τ and −τ̄ in these orientation conventions. This is a statement about
the actual harmonic field, not about nonzero momentum quantum photons. -/
noncomputable section
open Real Complex
namespace AdS5CFT4.Localization.RamifiedTorus
theorem alpha_total_S {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    alphaTotal d (sx x y) (sy x y) e (-a)=(Real.sqrt (denom x y):ℂ)*etaTotal d x y a e := by
  have Y:0<sy x y:=div_pos hy (denom_pos x hy)
  have L := alpha_hasDeriv hd Y (sx x y) e (-a)
  have R := (eta_hasDeriv hd hy x a e).const_mul (Real.sqrt (denom x y):ℂ)
  have E : (fun t : ℝ ↦theta d (sx x y) (sy x y) t (-a)) =
      (fun t : ℝ ↦(Real.sqrt (denom x y):ℂ)*theta d x y a t) :=
    funext (fun t ↦theta_S hd hy x a t)
  rw [E] at L
  exact L.unique R
theorem eta_total_S {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    etaTotal d (sx x y) (sy x y) e (-a)= -((Real.sqrt (denom x y):ℂ)*alphaTotal d x y a e) := by
  have Y:0<sy x y:=div_pos hy (denom_pos x hy)
  have L := (eta_hasDeriv hd Y (sx x y) e (-a)).scomp a ((hasDerivAt_id a).neg)
  have R := (alpha_hasDeriv hd hy x a e).const_mul (Real.sqrt (denom x y):ℂ)
  have E : (fun t : ℝ ↦theta d (sx x y) (sy x y) e (-t)) =
      (fun t : ℝ ↦(Real.sqrt (denom x y):ℂ)*theta d x y t e) :=
    funext (fun t ↦theta_S hd hy x t e)
  have Q : HasDerivAt (fun t:ℝ ↦theta d (sx x y) (sy x y) e (-t)) (-etaTotal d (sx x y) (sy x y) e (-a)) a := by
    simpa only [Function.comp_def,id_eq,neg_smul,one_smul] using L
  rw [E] at Q
  exact neg_eq_iff_eq_neg.mp (Q.unique R)
theorem normal_readout {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    alphaTotal d x y a e/theta d x y a e=
      2*π*(y:ℂ)*normalMean d x y a e-2*π*Complex.I*(x:ℂ)*tangentMean d x y a e := by
  rw [alpha_readout hd hy]
  unfold normalMean tangentMean;ring
theorem tangent_readout (d x y a e : ℝ) :
    etaTotal d x y a e/theta d x y a e= -2*π*Complex.I*tangentMean d x y a e := by
  rw [eta_readout]
  unfold tangentMean;ring
theorem transformed_ratios {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    alphaTotal d (sx x y) (sy x y) e (-a)/theta d (sx x y) (sy x y) e (-a)=
      etaTotal d x y a e/theta d x y a e ∧
    etaTotal d (sx x y) (sy x y) e (-a)/theta d (sx x y) (sy x y) e (-a)=
      -(alphaTotal d x y a e/theta d x y a e) := by
  have Z : ((Real.sqrt (denom x y):ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (sqrt_pos.2 (denom_pos x hy)).ne'
  constructor
  · rw [alpha_total_S hd hy,theta_S hd hy,mul_div_mul_left _ _ Z]
  · rw [eta_total_S hd hy,theta_S hd hy,neg_div,mul_div_mul_left _ _ Z]
theorem actual_flux_moments_S {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    normalMean d (sx x y) (sy x y) e (-a)=
      -(x:ℂ)*normalMean d x y a e-Complex.I*(y:ℂ)*tangentMean d x y a e ∧
    tangentMean d (sx x y) (sy x y) e (-a)=
      -(x:ℂ)*tangentMean d x y a e-Complex.I*(y:ℂ)*normalMean d x y a e := by
  have Y:0<sy x y:=div_pos hy (denom_pos x hy)
  obtain ⟨A,B⟩:=transformed_ratios hd hy x a e
  rw [normal_readout hd Y,tangent_readout] at A
  rw [tangent_readout,normal_readout hd hy] at B
  let P := normalMean d x y a e
  let N := tangentMean d x y a e
  let PP := normalMean d (sx x y) (sy x y) e (-a)
  let NN := tangentMean d (sx x y) (sy x y) e (-a)
  have pi0 : (π:ℂ)≠0:=ofReal_ne_zero.mpr pi_ne_zero
  have y0 : (y:ℂ)≠0:=ofReal_ne_zero.mpr hy.ne'
  have D0 : (denom x y:ℂ)≠0:=ofReal_ne_zero.mpr (denom_pos x hy).ne'
  have E2 : NN=-(x:ℂ)*N-I*(y:ℂ)*P := by
    apply mul_left_cancel₀ (show (-2*π*I:ℂ)≠0 by exact mul_ne_zero (mul_ne_zero (by norm_num) pi0) Complex.I_ne_zero)
    calc _= -(2*π*(y:ℂ)*P-2*π*I*(x:ℂ)*N) := B
      _=_:=by ring_nf;rw [Complex.I_sq];ring
  have A1 : (y:ℂ)*PP+I*(x:ℂ)*NN= -I*(denom x y:ℂ)*N := by
    have H := congrArg (fun z:ℂ ↦ (denom x y:ℂ)/(2*π)*z) A
    change (denom x y:ℂ)/(2*π)*(2*π*(sy x y:ℂ)*PP-2*π*I*(sx x y:ℂ)*NN)=_ at H
    unfold sy sx at H
    push_cast at H
    field_simp [D0,pi0] at H
    field_simp [D0,pi0]
    linear_combination H
  have E1 : PP=-(x:ℂ)*P-I*(y:ℂ)*N := by
    apply mul_left_cancel₀ y0
    calc _= -I*(denom x y:ℂ)*N-I*(x:ℂ)*NN := by linear_combination A1
      _=_:=by rw [E2];unfold denom;push_cast;ring_nf;rw [Complex.I_sq];ring
  exact ⟨E1,E2⟩
theorem actual_selfdual_moments_S {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    normalMean d (sx x y) (sy x y) e (-a)+tangentMean d (sx x y) (sy x y) e (-a)=
      -((x:ℂ)+Complex.I*(y:ℂ))*(normalMean d x y a e+tangentMean d x y a e) ∧
    normalMean d (sx x y) (sy x y) e (-a)-tangentMean d (sx x y) (sy x y) e (-a)=
      -((x:ℂ)-Complex.I*(y:ℂ))*(normalMean d x y a e-tangentMean d x y a e) := by
  obtain ⟨A,B⟩:=actual_flux_moments_S hd hy x a e
  rw [A,B]
  constructor <;>ring
#print axioms actual_flux_moments_S
#print axioms actual_selfdual_moments_S
end AdS5CFT4.Localization.RamifiedTorus
