import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.ProducedW
open Real MeasureTheory Finset Filter Set
open scoped Topology BigOperators NNReal
abbrev K:=Fin 3→ℝ
def kSq(k:K):ℝ:=∑i,k i^2
lemma kSq_nonneg(k:K):0≤kSq k:=by unfold kSq;positivity
def pref(v b:ℝ):ℝ:=exp (-(π/v)*b^2)/(2*π)^3
def raw(v:ℝ)(k:K):ℝ:=∏i:Fin 3,exp (-(π/v)*(k i)^2)
def occ(v b:ℝ)(k:K):ℝ:=pref v b*raw v k
theorem literal_weber_density(v b:ℝ)(k:K):occ v b k=exp (-(π/v)*(b^2+kSq k))/(2*π)^3:=by
 unfold occ pref raw kSq
 rw [←Real.exp_sum,←mul_sum]
 calc _= (exp (-(π/v)*b^2)*exp (-(π/v)*∑i:Fin 3,k i^2))/(2*π)^3:=by ring
  _=_:=by rw [←exp_add];congr 1;ring
lemma occ_pos(v b:ℝ)(k:K):0<occ v b k:=by rw [literal_weber_density];positivity
lemma occ_int {v:ℝ}(vp:0<v)(b:ℝ):Integrable (occ v b):=by
 have H:Integrable (raw v):=by
  change Integrable (fun k:K=>∏i:Fin 3,exp (-(π/v)*(k i)^2)) (Measure.pi (fun _:Fin 3=>(volume:Measure ℝ)))
  exact Integrable.fintype_prod (f:=fun (_:Fin 3) x=>exp (-(π/v)*x^2)) (μ:=fun _:Fin 3=>(volume:Measure ℝ)) (fun _=>integrable_exp_neg_mul_sq (div_pos pi_pos vp))
 exact H.const_mul (pref v b)
def pairNumber(v b:ℝ):ℝ:=∫k:K,occ v b k
theorem actual_number {v:ℝ}(vp:0<v)(b:ℝ):
 pairNumber v b=exp (-(π/v)*b^2)*(sqrt v)^3/(8*π^3):=by
 unfold pairNumber occ raw
 rw [integral_const_mul,integral_fintype_prod_volume_eq_prod (E:=fun _:Fin 3=>ℝ) (fun _ x=>exp (-(π/v)*x^2))]
 simp_rw [integral_gaussian,show π/(π/v)=v by field_simp [vp.ne',pi_ne_zero]]
 unfold pref
 simp [Fin.prod_univ_succ]
 ring
lemma number_pos {v:ℝ}(vp:0<v)(b:ℝ):0<pairNumber v b:=by rw [actual_number vp];positivity
lemma weighted_int {v:ℝ}(vp:0<v)(b:ℝ)(i:Fin 3):Integrable (fun k:K=>k i^2*occ v b k):=by
 let F:=fun j:Fin 3=>fun x:ℝ=>if j=i then x^2*exp (-(π/v)*x^2) else exp (-(π/v)*x^2)
 have H:Integrable (fun k:K=>∏j:Fin 3,F j (k j)):=by
  change Integrable _ (Measure.pi (fun _:Fin 3=>(volume:Measure ℝ)))
  apply Integrable.fintype_prod
  intro j
  unfold F
  by_cases h:j=i
  · simp only [h,if_true]
    simpa [rpow_two] using (integrable_rpow_mul_exp_neg_mul_sq (div_pos pi_pos vp) (s:=2) (by norm_num))
  · exact by simpa [h] using integrable_exp_neg_mul_sq (div_pos pi_pos vp)
 have Eq:(fun k:K=>k i^2*occ v b k)=fun k=>pref v b*∏j:Fin 3,F j (k j):=by
  funext k
  have T(j:Fin 3):F j (k j)=(if j=i then k j^2 else 1)*exp (-(π/v)*(k j)^2):=by unfold F;split_ifs<;>simp
  simp_rw [T,Finset.prod_mul_distrib]
  simp [occ,raw]
  ring
 rw [Eq]
 exact H.const_mul _
-- Exact dispersion; the complex norm gives the Euclidean two-component
-- triangle inequality, not an approximation of the photon/W dispersion.
def z(b x:ℝ)(k:K):ℂ:=(sqrt (kSq k+b^2):ℂ)+(x:ℂ)*Complex.I
def omega(b x:ℝ)(k:K):ℝ:=‖z b x k‖
lemma omega_value(b x:ℝ)(k:K):omega b x k=sqrt (kSq k+b^2+x^2):=by
 unfold omega z
 rw [Complex.norm_eq_sqrt_sq_add_sq]
 simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Real.sq_sqrt (show 0≤kSq k+b^2 by linarith [kSq_nonneg k,sq_nonneg b])]
lemma omega_lipschitz(b x y:ℝ)(k:K):|omega b x k-omega b y k|≤|x-y|:=by
 have H:=abs_norm_sub_norm_le (z b x k) (z b y k)
 have Eq:z b x k-z b y k=((x-y:ℝ):ℂ)*Complex.I:=by unfold z;push_cast;ring
 rw [Eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at H
 exact H
lemma omega_posbound(b x:ℝ)(k:K):|x|≤omega b x k:=by
 rw [omega_value]
 apply (Real.le_sqrt (abs_nonneg _) (by linarith [kSq_nonneg k,sq_nonneg b,sq_nonneg x])).2
 rw [sq_abs]
 linarith [kSq_nonneg k,sq_nonneg b]
def f(v b x:ℝ)(k:K):ℝ:=occ v b k*omega b x k
lemma f_cont(v b x:ℝ):Continuous (f v b x):=by
 unfold f occ raw pref omega z kSq
 fun_prop
lemma f_int {v:ℝ}(vp:0<v)(b x:ℝ):Integrable (f v b x):=by
 have H:=((((occ_int vp b).const_mul (1+b^2+x^2)).add (weighted_int vp b 0)).add (weighted_int vp b 1)).add (weighted_int vp b 2)
 apply H.mono' (f_cont v b x).aestronglyMeasurable
 filter_upwards with k
 rw [show ‖f v b x k‖ = f v b x k from Real.norm_of_nonneg (mul_nonneg (occ_pos v b k).le (norm_nonneg _))]
 unfold f
 change occ v b k*omega b x k≤(1+b^2+x^2)*occ v b k+k 0^2*occ v b k+k 1^2*occ v b k+k 2^2*occ v b k
 have S:0≤kSq k+b^2+x^2:=by linarith [kSq_nonneg k,sq_nonneg b,sq_nonneg x]
 have R:omega b x k≤1+kSq k+b^2+x^2:=by
  rw [omega_value,Real.sqrt_le_iff]
  constructor <;>nlinarith [sq_nonneg (kSq k+b^2+x^2)]
 have B:=mul_le_mul_of_nonneg_left R (occ_pos v b k).le
 unfold kSq at B
 simp only [Fin.sum_univ_succ,Fin.sum_univ_two] at B
 convert B using 1 <;> simp only [show (Fin.succ (0:Fin 2):Fin 3)=1 by decide,show ((Fin.succ (0:Fin 1)).succ:Fin 3)=2 by decide] <;> ring

def energy(v b x:ℝ):ℝ:=2*(∫k:K,f v b x k)
-- Literal sum over the two opposite charges in the created pair.
theorem actual_energy_sandwich {v:ℝ}(vp:0<v)(b x:ℝ):
 2*pairNumber v b*|x|≤energy v b x ∧ energy v b x≤energy v b 0+2*pairNumber v b*|x|:=by
 have I:=occ_int vp b
 have F:=f_int vp b x
 have G:=f_int vp b 0
 have L:=integral_mono (I.mul_const |x|) F (fun k=>mul_le_mul_of_nonneg_left (omega_posbound b x k) (occ_pos v b k).le)
 rw [integral_mul_const] at L
 have U:=integral_mono F (G.add (I.mul_const |x|)) (fun k=>by
   have T:omega b x k≤omega b 0 k+|x|:=by
    have B:=omega_lipschitz b x 0 k
    rw [sub_zero] at B
    linarith [le_abs_self (omega b x k-omega b 0 k)]
   simp only [Pi.add_apply]
   unfold f
   linarith [mul_le_mul_of_nonneg_left T (occ_pos v b k).le])
 simp only [Pi.add_apply] at U
 rw [integral_add G (I.mul_const |x|),integral_mul_const] at U
 unfold energy pairNumber
 constructor <;>linarith

theorem actual_strict_energy {v:ℝ}(vp:0<v)(b:ℝ):StrictMonoOn (energy v b) (Ici 0):=by
 intro x hx y hy xy
 have hx':0≤x:=hx
 have A(k:K):0<f v b y k-f v b x k:=by
  apply sub_pos.mpr
  unfold f
  apply mul_lt_mul_of_pos_left _ (occ_pos v b k)
  rw [omega_value,omega_value]
  exact Real.sqrt_lt_sqrt (by linarith [kSq_nonneg k,sq_nonneg b,sq_nonneg x]) (by nlinarith [mul_pos (sub_pos.mpr xy) (show 0<x+y by linarith)])
 have H:=integral_pos_of_integrable_nonneg_ne_zero (x:=(0:K)) ((f_cont v b y).sub (f_cont v b x)) ((f_int vp b y).sub (f_int vp b x)) (fun k=>(A k).le) (A 0).ne'
 simp only [Pi.sub_apply] at H
 rw [integral_sub (f_int vp b y) (f_int vp b x)] at H
 unfold energy;linarith

theorem actual_energy_lipschitz {v:ℝ}(vp:0<v)(b x y:ℝ):
 |energy v b x-energy v b y|≤2*pairNumber v b*|x-y|:=by
 have I:=occ_int vp b
 have F:=f_int vp b x
 have G:=f_int vp b y
 have Pt(k:K):‖f v b x k-f v b y k‖≤occ v b k*|x-y|:=by
  rw [Real.norm_eq_abs]
  unfold f
  rw [←mul_sub,abs_mul,abs_of_pos (occ_pos v b k)]
  exact mul_le_mul_of_nonneg_left (omega_lipschitz b x y k) (occ_pos v b k).le
 have B:=integral_mono (F.sub G).norm (I.mul_const |x-y|) Pt
 rw [integral_mul_const] at B
 have H:=norm_integral_le_integral_norm (μ:=volume) (fun k:K=>f v b x k-f v b y k)
 simp only [Real.norm_eq_abs,integral_sub F G] at H
 simp only [energy,←mul_sub,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),pairNumber]
 simp only [Pi.sub_apply,Real.norm_eq_abs] at B
 simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (H.trans B) (by norm_num : (0:ℝ) ≤ 2)

theorem energy_cont {v:ℝ}(vp:0<v)(b:ℝ):Continuous (energy v b):=by
 let L:ℝ≥0:=⟨2*pairNumber v b,(mul_pos (by norm_num) (number_pos vp b)).le⟩
 have H:LipschitzWith L (energy v b):=LipschitzWith.of_dist_le_mul (by intro x y; change dist (energy v b x) (energy v b y) ≤ (2*pairNumber v b)*dist x y; simpa [Real.dist_eq] using actual_energy_lipschitz vp b x y)
 exact H.continuous
-- Conservative energy budget after production: kinetic and all omitted
-- additional positive contributions cannot make this upper bound larger.
theorem actual_finite_excursion {v:ℝ}(vp:0<v)(b x Kbudget:ℝ)(budget:energy v b x≤energy v b 0+Kbudget):
 |x|≤(energy v b 0+Kbudget)/(2*pairNumber v b):=by
 apply (le_div_iff₀ (mul_pos (by norm_num) (number_pos vp b))).2
 linarith [(actual_energy_sandwich vp b x).1]
#print axioms actual_number
#print axioms actual_energy_sandwich
#print axioms actual_strict_energy
#print axioms actual_energy_lipschitz
#print axioms actual_finite_excursion
end AdS5CFT4.Moduli.ProducedW
