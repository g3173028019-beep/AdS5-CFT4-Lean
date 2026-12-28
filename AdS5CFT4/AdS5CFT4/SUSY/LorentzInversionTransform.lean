import AdS5CFT4.SUSY.LorentzInversionGaussMass
import AdS5CFT4.SUSY.RecombineParameterContinuity

/-! Actual compact interval crossed-identity integral under
the same verified logit Jacobian. The kernel is the physical
k_{2h} = z^h ₂F₁(h,h;2h;z). We integrate it against the true
power-law (z/(1-z))^d with measure dz/z², in its convergent
domain. No contour extension is used here. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion
open Real MeasureTheory Set Filter
open PositiveBlock Blocks

def alpha(k:ℕ)(d:ℝ):ℝ:=height k+d-1
def beta(d:ℝ):ℝ:=1-d
def rawKernel(k:ℕ)(d z:ℝ):ℝ:=
 z^(alpha k d-1)*(1-z)^(beta d-1)*series (height k) z

lemma ab_sum(k:ℕ)(d:ℝ):alpha k d+beta d=height k:=by unfold alpha beta;ring
lemma alpha_pos(k:ℕ){d:ℝ}(hd:0<d):0<alpha k d:=by
 unfold alpha height
 have k0:0≤(k:ℝ):=by positivity
 linarith
lemma beta_pos_domain{d:ℝ}(hd:d<1):0<beta d:=by unfold beta;linarith

theorem rawKernel_actual(k:ℕ)(d:ℝ){z:ℝ}(hz:0<z)(h1:z<1):
 rawKernel k d z=realSeed (height k) z*(z/(1-z))^d/z^2:=by
 have q:0<1-z:=sub_pos.mpr h1
 unfold rawKernel alpha beta realSeed
 rw [show height k+d-1-1=height k+d-2 by ring,
  show 1-d-1= -d by ring,rpow_sub hz,rpow_add hz,
  rpow_neg q.le,div_rpow hz.le q.le,
  show z^(2:ℝ)=z^(2:ℕ) by norm_cast]
 ring

theorem rawKernel_seed(k:ℕ){z:ℝ}(hz:0<z)(h1:z<1):
 (realSeed (height k) z:ℂ)=seed 0 0 (height k) z:=
 real_seed (height_pos k) hz.le h1

theorem logit_pull(k:ℕ)(d x:ℝ):
 (sigmoid x*(1-sigmoid x))*rawKernel k d (sigmoid x)=
 gaussDensity k (alpha k d) (beta d) x:=by
 let z:=sigmoid x
 have hz:0<z:=sigmoid_pos x
 have q:0<1-z:=sub_pos.mpr (sigmoid_lt_one x)
 have A:z*z^(alpha k d-1)=z^alpha k d:=by
  calc
   _=z^(1:ℝ)*z^(alpha k d-1):=by rw [rpow_one]
   _=_:=by rw [←rpow_add hz];congr 1;ring
 have B:(1-z)*(1-z)^(beta d-1)=(1-z)^beta d:=by
  calc
   _=(1-z)^(1:ℝ)*(1-z)^(beta d-1):=by rw [rpow_one]
   _=_:=by rw [←rpow_add q];congr 1;ring
 unfold rawKernel gaussDensity rho
 change (z*(1-z))*(z^(alpha k d-1)*(1-z)^(beta d-1)*series (height k) z)=_
 calc
  _=(z*z^(alpha k d-1))*((1-z)*(1-z)^(beta d-1))*series (height k) z:=by ring
  _=_:=by rw [A,B]

theorem actual_raw_integral(k:ℕ){d:ℝ}(hd:0<d)(h1:d<1):
 (∫z in Ioo (0:ℝ) 1,rawKernel k d z)=totalMass k (alpha k d) (beta d):=by
 have H:=integral_image_eq_integral_deriv_smul_of_monotoneOn
  (s:=Set.univ) MeasurableSet.univ
  (fun x _↦(hasDerivAt_sigmoid x).hasDerivWithinAt) (sigmoid_strictMono.monotone.monotoneOn Set.univ)
  (rawKernel k d)
 rw [Set.image_univ,range_sigmoid,setIntegral_univ] at H
 calc
  _=∫x,gaussDensity k (alpha k d) (beta d) x:=by
   apply H.trans
   apply integral_congr_ae
   filter_upwards with x
   exact logit_pull k d x
  _=totalMass k (alpha k d) (beta d):=gauss_mass k (alpha_pos k hd) (beta_pos_domain h1) (ab_sum k d)

theorem raw_integrable(k:ℕ){d:ℝ}(hd:0<d)(h1:d<1):
 IntegrableOn (rawKernel k d) (Ioo (0:ℝ) 1):=by
 apply Integrable.of_integral_ne_zero
 rw [actual_raw_integral k hd h1]
 unfold totalMass
 have a0:=alpha_pos k hd;have b0:=beta_pos_domain h1;have hp:=height_pos k
 exact (mul_pos (div_pos (beta_pos hp b0) (beta_pos hp hp)) (beta_pos a0 b0)).ne'

#print axioms rawKernel_actual
#print axioms rawKernel_seed
#print axioms logit_pull
#print axioms actual_raw_integral
#print axioms raw_integrable
end AdS5CFT4.SUSY.LorentzInversion
