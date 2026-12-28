import AdS5CFT4.Protected.SO6TwentyCompleteGram
import AdS5CFT4.Protected.SO6TwentyReducedSpectrum
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace AdS5CFT4.Protected.TwentyResolve
open Matrix Finset Filter Set
open AdS5CFT4.Protected.TwentyKSource AdS5CFT4.Protected.TwentyKSource.Long
open scoped Topology
abbrev Vec:=Fin 4→ℝ
abbrev Mat:=Matrix (Fin 4) (Fin 4) ℝ
def ham(e:ℝ):Mat:=!![12,-4,24*e,8*e;-4,8,-24*e,-8*e;8*e,4*e,12,4;-4*e,-12*e,0,0]
def gram(e:ℝ):Mat:=
 !![2*(1-5*e^2+15*e^4),1-10*e^2+30*e^4,8*e-10*e^3,6*e-10*e^3;
 1-10*e^2+30*e^4,3-10*e^2+30*e^4,4*e-10*e^3,8*e-10*e^3;
 8*e-10*e^3,4*e-10*e^3,6-2*e^2,2+6*e^2;
 6*e-10*e^3,8*e-10*e^3,2+6*e^2,4+2*e^2]
def src:Vec:=![0,0,1,0]
def M(e z:ℝ):Mat:=z•(1:Mat)-ham e
def cubic(u z:ℝ):ℝ:=z^3-32*z^2+(320-160*u)*z-960+640*u
def charPoly(u z:ℝ):ℝ:=z*cubic u z
def numer20(u z:ℝ):ℝ:=(3-u)*z^3+(-60+68*u)*z^2+(240-80*u+160*u^2)*z-6400*u^2

theorem actual_det(e z:ℝ):(M e z).det=charPoly (e^2) z:=by
 have E:M e z=!![z-12,4,-24*e,-8*e;4,z-8,24*e,8*e;-8*e,-4*e,z-12,-4;4*e,12*e,0,z]:=by ext i j;fin_cases i <;>fin_cases j <;>simp [M,ham]<;>ring
 rw [E,Matrix.det_succ_row_zero,Fin.sum_univ_four]
 simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ,charPoly,cubic]
 ring

theorem actual_selfadjoint(e:ℝ):gram e*ham e=(ham e).transpose*gram e:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [gram,ham,Matrix.mul_apply,Fin.sum_univ_four] <;>ring

def w(e z:ℝ):Vec:=![24*e*z*(z-4),-24*e*z*(z-8),z^3-20*z^2+80*z+e^2*(640-64*z),192*e^2*(z-10)]
theorem actual_adjugate(e z:ℝ):M e z *ᵥ w e z=charPoly (e^2) z • src:=by
 ext i;fin_cases i <;>norm_num [M,ham,w,charPoly,cubic,src,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;>ring

def resolved(e z:ℝ):Vec:=fun i=>w e z i/charPoly (e^2) z
theorem actual_resolvent(e z:ℝ)(P:charPoly (e^2) z≠0):M e z *ᵥ resolved e z=src:=by
 have R:resolved e z=(charPoly (e^2) z)⁻¹ • w e z:=by ext i;simp [resolved,div_eq_mul_inv,mul_comm]
 rw [R,Matrix.mulVec_smul,actual_adjugate,smul_smul,inv_mul_cancel₀ P,one_smul]
theorem unique_resolvent(e z:ℝ)(P:charPoly (e^2) z≠0)(v:Vec)(h:M e z *ᵥ v=src):v=resolved e z:=by
 apply Matrix.mulVec_injective_of_det_ne_zero (M:=M e z) (by simpa [actual_det] using P)
 rw [h,actual_resolvent e z P]

def metric(e:ℝ)(v w:Vec):ℝ:=dotProduct v (gram e *ᵥ w)
lemma source_norm(e:ℝ):metric e src src=2*(3-e^2):=by norm_num [metric,gram,src,Matrix.mulVec,dotProduct,Fin.sum_univ_four];ring
lemma source_num(e z:ℝ):metric e src (w e z)=2*numer20 (e^2) z:=by norm_num [metric,gram,src,w,numer20,Matrix.mulVec,dotProduct,Fin.sum_univ_four];ring

def R(u z:ℝ):ℝ:=numer20 u z/((3-u)*charPoly u z)
theorem actual_normalized(e z:ℝ)(P:charPoly (e^2) z≠0)(E:3-e^2≠0):metric e src (resolved e z)/metric e src src=R (e^2) z:=by
 have A:metric e src (resolved e z)=metric e src (w e z)/charPoly (e^2) z:=by simp only [metric,Matrix.mulVec,dotProduct,resolved,Fin.sum_univ_four];ring
 rw [A,source_norm,source_num,R]
 field_simp [P,E] <;>ring

def scale(N:ℕ):ℂ:=8*d (N:ℂ)*(N:ℂ)^2
lemma physical_gram(N:ℕ)(H : 0 < N):closed20 (N:ℂ)=scale N • (gram (1/(N:ℝ))).map Complex.ofReal:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [closed20,scale,d,gram,Matrix.smul_apply,smul_eq_mul] <;>push_cast <;>field_simp [show (N:ℂ)≠0 by exact_mod_cast H.ne'] <;>ring
lemma physical_ham(N:ℕ)(H : 0 < N):AdS5CFT4.Protected.SixSinglet.SmallRank.Twenty.rawH N=(N:ℝ)•ham (1/(N:ℝ)):=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [AdS5CFT4.Protected.SixSinglet.SmallRank.Twenty.rawH,ham,Matrix.smul_apply,smul_eq_mul] <;>field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne'] <;>ring

variable {ι a:Type*}[Fintype ι][DecidableEq ι][Fintype a][DecidableEq a]
def measuredMetric(Z:ZFields a ι)(v w:Vec):ℂ:=dotProduct (fun i=>(v i:ℂ)) (measured20 Z *ᵥ (fun i=>(w i:ℂ)))
theorem actual_metric(N:ℕ)(H : 0 < N)(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z)(D:DiagFacts (N:ℂ) Z)(v w:Vec):
 measuredMetric Z v w=scale N*(metric (1/(N:ℝ)) v w:ℂ):=by
 unfold measuredMetric
 rw [actual_measured20 _ (by exact_mod_cast H.ne') Z G D,physical_gram N H]
 simp only [metric,Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Fin.sum_univ_four]
 push_cast;ring

theorem physical_R(N:ℕ)(H:4≤N)(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z)(D:DiagFacts (N:ℂ) Z)(z:ℝ)
 (P:charPoly ((1/(N:ℝ))^2) z≠0):measuredMetric Z src (resolved (1/(N:ℝ)) z)/measuredMetric Z src src=(R ((1/(N:ℝ))^2) z:ℂ):=by
 have Q:4≤(N:ℝ):=by exact_mod_cast H
 have E:3-(1/(N:ℝ))^2≠0:=by
  have J:0<(N:ℝ)^2:=by positivity
  rw [div_pow,one_pow]
  have T:1/(N:ℝ)^2<3:=(div_lt_iff₀ J).2 (by nlinarith)
  linarith
 have F:d (N:ℂ)≠0:=by unfold d;exact_mod_cast (show (N:ℝ)^2-1≠0 by nlinarith)
 have C:scale N≠0:=by unfold scale;exact mul_ne_zero (mul_ne_zero (by norm_num) F) (pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega)))
 rw [actual_metric N (by omega) Z G D,actual_metric N (by omega) Z G D,mul_div_mul_left _ _ C,←Complex.ofReal_div,actual_normalized _ _ P E]

theorem planar_R(z:ℝ)(P:charPoly 0 z≠0):R 0 z=1/(z-12):=by
 have A:charPoly 0 z=z*(z-12)*(z^2-20*z+80):=by unfold charPoly cubic;ring
 have B:numer20 0 z=3*z*(z^2-20*z+80):=by unfold numer20;ring
 have Q:z*(z-12)*(z^2-20*z+80)≠0:=by simpa only [A] using P
 obtain ⟨Q1,Q2⟩:=mul_ne_zero_iff.mp Q
 obtain ⟨Q3,Q4⟩:=mul_ne_zero_iff.mp Q1
 unfold R;rw [A,B]
 let q := z^2-20*z+80
 have Hq:q≠0:=Q2
 change 3*z*q/((3-0)*(z*(z-12)*q))=1/(z-12)
 field_simp [Hq,Q3,Q4] <;>ring

theorem protected_residue(u:ℝ)(H:0≤u)(H1:u≤1/4):
 Tendsto (fun z:ℝ=>z*R u z) (𝓝[≠] 0) (𝓝 (20*u^2/((3-u)*(3-2*u)))):=by
 have A:3-u≠0:=by linarith
 have B:cubic u 0≠0:=by unfold cubic;norm_num;linarith
 have E:ContinuousAt (fun z=>cubic u z) 0:=by unfold cubic;fun_prop
 have T:ContinuousAt (fun z=>numer20 u z/((3-u)*cubic u z)) 0:=by unfold numer20;fun_prop (disch:=exact mul_ne_zero A B)
 have J:numer20 u 0/((3-u)*cubic u 0)=20*u^2/((3-u)*(3-2*u)):=by
  unfold numer20 cubic;norm_num
  have K : -960+640*u = -320*(3-2*u) := by ring
  rw [K]
  let q := 3-2*u
  have Hq:q≠0:=by dsimp [q];linarith
  change (-(6400*u^2))/((3-u)*(-320*q))=20*u^2/((3-u)*q)
  field_simp [A,Hq] <;>ring
 rw [←J]
 apply (T.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ),(E.eventually_ne B).filter_mono nhdsWithin_le_nhds] with z Z P
 have Z0:z≠0:=by simpa using Z
 unfold R charPoly
 field_simp [Z0,A,P] <;>ring

#print axioms actual_det
#print axioms actual_selfadjoint
#print axioms actual_resolvent
#print axioms physical_R
#print axioms protected_residue
end AdS5CFT4.Protected.TwentyResolve
