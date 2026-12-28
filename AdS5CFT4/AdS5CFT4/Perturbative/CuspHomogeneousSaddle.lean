import AdS5CFT4.Perturbative.NullCuspArea

/-! # Why this scale-invariant Wilson sheet has z=√2ρ

Take the *entire* boost/dilation homogeneous family z=kρ, x⁰=ρ coshη, x¹=ρ sinhη.
Its pullback from the original Poincaré patch is computed before choosing k.
The area density is stationary on the distinguished surface and is in fact
maximal in this timelike-normal family (not a positivity/minimization claim).
Limits with finite light coordinates at z→0 can reach only the two rays. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp
open Real Penrose AdS5CFT4.Moduli CircularString Filter
open scoped Topology
set_option linter.unusedSimpArgs false

def bdVel (s y a b : ℝ) :=vec (rho s*(a*cosh y+b*sinh y)) (rho s*(a*sinh y+b*cosh y))
def scaledVel (k s y a b : ℝ) :=
  pvel (k*rho s) (boundary s y) (k*rho s*a) (bdVel s y a b)

theorem scaled_metric {k : ℝ} (hk : k≠0) (s y a b c d : ℝ) :
    amb (scaledVel k s y a b) (scaledVel k s y c d)=((k^2-1)*a*c+b*d)/k^2 :=by
  have r : rho s≠0:=Real.exp_ne_zero s
  rw [scaledVel,scaledVel,poinc_metric (mul_ne_zero hk r)];simp only [bdVel,mink]
  field_simp [r,hk]
  linear_combination (norm:=ring) (-a*c+b*d)*(Real.cosh_sq_sub_sinh_sq y)

def scaleDensity (k : ℝ) := sqrt (k^2-1)/k^2
theorem scaled_element {k : ℝ} (hk : 1<k) (s y : ℝ) :
    density (scaledVel k s y 1 0) (scaledVel k s y 0 1)=scaleDensity k := by
  have K : 0<k:=by linarith
  unfold density scaleDensity
  simp only [scaled_metric K.ne',mul_one,mul_zero,zero_mul,zero_add,add_zero,one_mul,zero_div,zero_pow,OfNat.ofNat_ne_zero,
    not_false_eq_true,sub_zero]
  rw [show (k^2-1)/k^2*(1/k^2)=(k^2-1)/(k^2)^2 by ring]
  simp only [zero_pow (by decide : 2≠0), sub_zero]
  rw [Real.sqrt_div (by nlinarith : 0≤k^2-1),Real.sqrt_sq (sq_nonneg _)]

theorem scale_selector {k : ℝ} (K : 1<k) :
    scaleDensity k≤1/2 ∧ (scaleDensity k=1/2 ↔ k=1/rad) := by
  have h : 0<k^2:=sq_pos_of_pos (by linarith)
  have H := Real.sq_sqrt (show 0≤k^2-1 by nlinarith)
  have S:=Real.sqrt_nonneg (k^2-1)
  have T : 0<1/rad:=one_div_pos.2 rad_pos
  have R : (1/rad)^2=2:=by rw [div_pow,rad_sq];norm_num
  unfold scaleDensity
  constructor
  · apply (div_le_iff₀ h).2
    nlinarith [sq_nonneg (k^2-2),sq_nonneg (sqrt (k^2-1)-k^2/2)]
  · rw [div_eq_iff h.ne']
    constructor
    · intro e
      have p : (k^2-2)^2=0 :=by rw [e] at H;nlinarith
      have q : k^2=2:=by nlinarith [sq_eq_zero_iff.mp p]
      nlinarith [sq_nonneg (k-1/rad),sq_nonneg (k+1/rad),mul_self_inj_of_nonneg (show 0≤k by linarith) T.le]
    · rintro rfl;rw [R];norm_num

theorem boundary_relation (s y : ℝ) : plus s y*minus s y=(z s)^2/2 := by
  rw [(light_coords s y).1,(light_coords s y).2,←Real.exp_add,show s+y+(s-y)=s+s by ring,Real.exp_add]
  unfold z rho
  field_simp [rad_pos.ne']
  linear_combination (norm:=ring) 2*rad_sq

theorem only_null_rays {ι : Type*} {l : Filter ι} [l.NeBot] (s y : ι→ℝ) {p m : ℝ}
    (zh : Tendsto (fun i=>z (s i)) l (𝓝 0)) (ph : Tendsto (fun i=>plus (s i) (y i)) l (𝓝 p))
    (mh : Tendsto (fun i=>minus (s i) (y i)) l (𝓝 m)) : p=0 ∨ m=0 := by
  have w:=((zh.pow 2).div_const 2)
  have u : Tendsto (fun i=>plus (s i) (y i)*minus (s i) (y i)) l (𝓝 0) :=by
    simp only [boundary_relation];simpa using w
  exact mul_eq_zero.mp (tendsto_nhds_unique (ph.mul mh) u)

end AdS5CFT4.Perturbative.NullCusp
#print axioms AdS5CFT4.Perturbative.NullCusp.scale_selector
#print axioms AdS5CFT4.Perturbative.NullCusp.only_null_rays
