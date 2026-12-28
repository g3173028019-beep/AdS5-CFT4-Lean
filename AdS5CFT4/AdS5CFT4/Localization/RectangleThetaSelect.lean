import AdS5CFT4.Localization.RectangleThetaPeriod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # Actual charge-k support of the modular theta projection
The short period 1/c of row c kills nondivisors c∤k under the
true character integral; no terms are thrown away formally.
The normalized even real Fourier coefficient is therefore a
finite sum over the genuine positive divisors.
-/
noncomputable section
open Real Filter MeasureTheory Set Function Finset Matrix
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open DGWLattice IIBR4Lattice

def char(k:ℕ)(x:ℝ):ℂ:=Complex.exp ((2*π*(k:ℝ)*x:ℝ)*Complex.I)
theorem char_add(k:ℕ)(x z:ℝ):char k (x+z)=char k x*char k z:=by
  unfold char;rw [←Complex.exp_add];push_cast;congr 1;ring
theorem char_one(k:ℕ):char k 1=1:=by
  unfold char;rw [Complex.exp_eq_one_iff]
  refine ⟨(k:ℤ),?_⟩
  push_cast;ring
theorem char_period(k:ℕ):Periodic (char k) 1:=by intro x;rw [char_add,char_one,mul_one]
theorem char_norm(k:ℕ)(x:ℝ):‖char k x‖=1:=by unfold char;rw [Complex.norm_exp_mul_I];simp
theorem char_re(k:ℕ)(x:ℝ):(char k x).re=osc k x:=by unfold char osc;rw [Complex.exp_re];simp
theorem char_nondivisor(k:ℕ){c:ℤ}(C:c≠0)(H:¬c∣(k:ℤ)):char k (1/(c:ℝ))≠1:=by
  intro E
  unfold char at E
  rw [Complex.exp_eq_one_iff] at E
  obtain ⟨m,M⟩:=E
  have J:=congrArg Complex.im M
  simp [Complex.mul_im,Complex.mul_re] at J
  have C0:(c:ℝ)≠0:=by exact_mod_cast C
  field_simp [C0,pi_ne_zero] at J
  have D:(c:ℤ)*m=k:=by exact_mod_cast (show (c:ℝ)*m=k by nlinarith)
  exact H ⟨m,D.symm⟩

theorem row_cell(y x:ℝ)(Y:0 < y)(c d:ℤ):
    cell (vcost y x Y ![c,d])=w c y ((c:ℝ)*x+d):=by
  unfold w
  rw [vcost_real]
  congr 1
  unfold MUV.R hcost
  change π/y*(((d:ℝ)+(c:ℝ)*x)^2+((c:ℝ)*y)^2)=π/y*(((c:ℝ)*x+(d:ℝ))^2+((c:ℝ)*y)^2)
  ring

theorem line_measurable(y:ℝ)(c:ℤ):Measurable (line y c):=by
  unfold line;exact (period_measurable c y).comp (by fun_prop)

theorem line_int(y:ℝ)(Y:0 < y)(c:ℤ):Integrable (line y c) unit:=by
  have U:Summable (fun d:ℤ↦cap y Y ![c,d]):=
    (cap_sum y Y).comp_injective (fun i j H↦by have E:=congrArg (fun v:Lattice↦v 1) H;simpa using E)
  apply (integrable_const (∑'d:ℤ,cap y Y ![c,d])).mono' (line_measurable y c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x A
  have H(d:ℤ):‖w c y ((c:ℝ)*x+d)‖≤cap y Y ![c,d]:=by
    rw [Real.norm_eq_abs,←row_cell y x Y]
    exact cell_bound y x Y (abs_le.mpr ⟨by linarith [A.1],A.2⟩) _
  have S:Summable (fun d:ℤ↦‖w c y ((c:ℝ)*x+d)‖):=U.of_nonneg_of_le (fun _↦norm_nonneg _) H
  unfold line periodize
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum H U)

theorem periodic_kill(k:ℕ)(f:ℝ→ℝ)(δ:ℝ)(P:Periodic f 1)(Q:Periodic f δ)(H:char k δ≠1):
    (∫x in (0:ℝ)..1,char k x*(f x:ℂ))=0:=by
  let g(t:ℝ):ℂ:=char k t*(f t:ℂ)
  have G:Periodic g 1:=fun x↦by unfold g;rw [char_period k x,P x]
  have E(x:ℝ):g (x+δ)=char k δ*g x:=by unfold g;rw [char_add,Q x];ring
  have R:=intervalIntegral.integral_comp_add_right (a:=0) (b:=1) g δ
  simp_rw [E] at R
  rw [intervalIntegral.integral_const_mul,zero_add,add_comm (1:ℝ) δ,G.intervalIntegral_add_eq δ 0,zero_add] at R
  change (∫x in (0:ℝ)..1,g x)=0
  exact (mul_eq_zero.mp (show (char k δ-1)*(∫x in (0:ℝ)..1,g x)=0 by rw [sub_mul,R,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr H)

def projection(k:ℕ)(y:ℝ)(c:ℤ):ℝ:=∫x:ℝ,osc k x*line y c x ∂unit

theorem projection_kill(k:ℕ)(y:ℝ)(Y:0 < y){c:ℤ}(C:c≠0)(H:¬c∣(k:ℤ)):
    projection k y c=0:=by
  have I:=line_int y Y c
  have J:Integrable (fun x:ℝ↦char k x*(line y c x:ℂ)) unit:=by
    apply I.norm.mono' (by apply Measurable.aestronglyMeasurable; exact
      (show Measurable (char k) by unfold char;fun_prop).mul (Complex.continuous_ofReal.measurable.comp (line_measurable y c)))
    filter_upwards with x
    rw [norm_mul,char_norm,one_mul,Complex.norm_real]
  have E:=periodic_kill k (line y c) (1/(c:ℝ)) (line_period y c) (line_short y C) (char_nondivisor k C H)
  rw [intervalIntegral.integral_of_le zero_le_one] at E
  have Z:=integral_re J
  rw [E] at Z
  simpa only [Complex.zero_re,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,char_re,projection] using Z

theorem projection_zero(k:ℕ)(K:0 < k)(y:ℝ):projection k y 0=0:=by
  have E(x:ℝ):line y 0 x=periodize 0 y 0:=by unfold line;norm_num
  unfold projection
  simp_rw [E]
  rw [integral_mul_const,cos_average_zero k K,zero_mul]

theorem line_mirror(y:ℝ)(c:ℤ)(x:ℝ):line y (-c) x=line y c x:=by
  unfold line periodize
  nth_rw 1 [←tsum_comp_neg]
  apply tsum_congr
  intro d
  unfold w hcost
  push_cast
  congr 2 <;>ring
theorem projection_mirror(k:ℕ)(y:ℝ)(c:ℤ):projection k y (-c)=projection k y c:=by
  unfold projection;simp_rw [line_mirror]

theorem positive_projection(k p:ℕ)(K:0 < k)(P:0 < p)(y:ℝ)(Y:0 < y):
    projection k y p=(if p∣k then sqrt y*schwinger p (k/p:ℕ) (π*y) else 0):=by
  by_cases H:p∣k
  · rw [if_pos H]
    have E:(p*(k/p):ℕ)=k:=Nat.mul_div_cancel' H
    unfold projection
    have R:=positive_line_transform y Y (p:ℤ) ((k/p:ℕ):ℤ) (by exact_mod_cast P)
    have E0:(p:ℤ)*((k/p:ℕ):ℤ)=(k:ℤ):=by exact_mod_cast E
    rw [E0] at R
    simpa only [Int.cast_natCast] using R
  · rw [if_neg H]
    have C:(p:ℤ)≠0:=by exact_mod_cast P.ne'
    have D:¬(p:ℤ)∣(k:ℤ):=fun E↦H (Int.natCast_dvd_natCast.mp E)
    exact projection_kill k y Y C D
#print axioms projection_kill
#print axioms positive_projection
end AdS5CFT4.Localization.RectangleBorel
