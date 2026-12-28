import AdS5CFT4.Moduli.D1D3FunnelSpectator
import AdS5CFT4.Moduli.D3BIonTransverseSphere
/-! Independent abelian BIon spectator angular term matched to finite matrix D1 funnel.
Sphere harmonic round-average normalization ∫Y²/(4π)=1 and ∫|∇Y|²/(4π)=l(l+1).
Nonabelian quadratic action, truncation and overlap validity from hep-th/9911136v2
eqs65–70, sec5 p19; not all-order BI. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Moduli.D1D3Funnel.Spectator
open AdS5CFT4.Moduli.D3BIon.Transverse
def angularGrad(r wt wr a b:ℝ):Tang:=Sum.elim ![wt,wr] ![a/r,b/r]
/-- Actual local spherical D3 spectator action with both angular gradients. -/
theorem actual_D3_angular_jet {r θ:ℝ}(rp:0<r)(ht:θ∈Icc 0 Real.pi)(T Q wt wr a b:ℝ):
    Tendsto (fun e:ℝ=>(coordLag T (Q/r^2) (Q/r^2) 0 r θ e (angularGrad r wt wr a b)-
      coordLag T (Q/r^2) (Q/r^2) 0 r θ 0 (angularGrad r wt wr a b))/e^2)
      (𝓝[≠]0) (𝓝 (T*sin θ/2*((r^2+Q^2/r^2)*wt^2-r^2*wr^2-a^2-b^2))) :=by
  have P:(Q/r^2)^2=(Q/r^2)^2+(0:ℝ)^2:=by ring
  have J:=(true_transverse_quadratic P T (angularGrad r wt wr a b)).const_mul (r^2*sin θ)
  have L:r^2*sin θ*(-T*quad (Q/r^2) (angularGrad r wt wr a b)/2)=
      T*sin θ/2*((r^2+Q^2/r^2)*wt^2-r^2*wr^2-a^2-b^2):=by
    simp [quad,angularGrad]
    field_simp [rp.ne'] <;>ring
  rw [L] at J
  apply J.congr
  intro e
  rw [actual_spherical_density ht,actual_spherical_density ht]
  ring
def angularEigen(l:ℕ):ℝ:=(l:ℝ)*(l+1)
def d3Mode(T Q r wt wr f:ℝ)(l:ℕ):ℝ:=2*Real.pi*T*((r^2+Q^2/r^2)*wt^2-r^2*wr^2-angularEigen l*f^2)
def weight3(k:ℕ)(lam s:ℝ):ℝ:=1+(lam*(k:ℝ)/2)^2/s^4
def weight1(k l:ℕ)(lam s:ℝ):ℝ:=1+lam^2*(((k:ℝ)^2-1)/4-angularEigen l/6)/s^4
/-- Original D3 scalar embedding Q/σ, actual radial Jacobian Q/σ²;
selected trace norm N matches angular average. -/
theorem actual_D3_mode_transform {k:ℕ}(hk:0<k){lam s:ℝ}(hl:0<lam)(hs:0<s)
    (T wt wz f:ℝ)(l:ℕ):
    let Q:=lam*(k:ℝ)/2
    d3Mode (T/(2*Real.pi*lam)) Q (Q/s) wt ((-Q/(Q/s)^2)*wz) f l * (Q/s^2)=
      T*k/2*(weight3 k lam s*wt^2-wz^2-angularEigen l/s^2*f^2):=by
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  dsimp [d3Mode,weight3]
  field_simp [hl.ne',hs.ne',K,Real.pi_ne_zero] <;>ring
theorem actual_D1_weight(k l:ℕ)(lam:ℝ){s:ℝ}(hs:0<s):
    Hmode k lam s ((l:ℂ)*(l+1))=(weight1 k l lam s:ℂ):=by
  unfold Hmode H0 weight1 angularEigen
  push_cast
  have S:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  field_simp [S] <;>ring
theorem finite_kinetic_positive {k l:ℕ}(h:l<k)(lam s:ℝ):1≤weight1 k l lam s:=by
  have A:(l:ℝ)+1≤k:=by exact_mod_cast Nat.succ_le_of_lt h
  have L:0≤(l:ℝ):=by positivity
  have K:1≤(k:ℝ):=by linarith
  have D:0≤(k:ℝ)^2-1-2*angularEigen l/3:=by
    unfold angularEigen
    nlinarith [mul_nonneg (show 0≤(k:ℝ)-l-1 by linarith) (show 0≤(k:ℝ)+l by positivity),
     mul_nonneg (sub_nonneg.mpr K) (show 0≤(k:ℝ)+3 by positivity)]
  unfold weight1
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity))
theorem exact_relative_deficit {k:ℕ}(hk:0<k)(l:ℕ){lam s:ℝ}(hl:0<lam)(hs:0<s):
    (weight3 k lam s-weight1 k l lam s)/(weight3 k lam s-1)=
      (1+2*angularEigen l/3)/(k:ℝ)^2:=by
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  unfold weight3 weight1
  rw [show 1+(lam*(k:ℝ)/2)^2/s^4-1=(lam*(k:ℝ)/2)^2/s^4 by ring]
  field_simp [K,hl.ne',hs.ne'] <;>ring
/-- Controlled overlap margin, not sharp physical cutoff. -/
theorem overlap_iff {Q b:ℝ}(hq:0<Q)(hb:0<b):
    (∃s:ℝ,b<s ∧ b<Q/s)↔b^2<Q:=by
  constructor
  · rintro ⟨s,H,J⟩
    have hs:0<s:=hb.trans H
    have T:= (lt_div_iff₀ hs).mp J
    nlinarith [mul_pos hb (sub_pos.mpr H)]
  · intro H
    have A:b<Q/b:=(lt_div_iff₀ hb).mpr (by nlinarith)
    let s:ℝ:=(b+Q/b)/2
    have S:b<s:=by dsimp [s];linarith
    have U:s<Q/b:=by dsimp [s];linarith
    refine ⟨s,S,(lt_div_iff₀ (hb.trans S)).mpr ?_⟩
    nlinarith [(lt_div_iff₀ hb).mp U]
#print axioms actual_D3_angular_jet
#print axioms actual_D3_mode_transform
#print axioms actual_D1_weight
#print axioms finite_kinetic_positive
#print axioms exact_relative_deficit
#print axioms overlap_iff
end AdS5CFT4.Moduli.D1D3Funnel.Spectator
