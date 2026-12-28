import AdS5CFT4.Protected.D4R4AngularSew
import AdS5CFT4.Protected.R4ScalarPairKKMix
noncomputable section
namespace AdS5CFT4.Protected.D4R4Angular
open Real MeasureTheory Set Filter Finset AdS5CFT4.Moduli.Localized
open AdS5CFT4.Localization.VirasoroContact
open AdS5CFT4.Localization.IIBR4Constant (zeta)
open AdS5CFT4.Protected.KKScalarBubble (vol5 physical_vol5 flatRho10 actual_flatRho10)
open scoped Topology RealInnerProductSpace
local instance : IsFiniteMeasure sphere8Measure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure Ambient9).toSphere))
lemma kernelZ_L1(u v:Ambient9):Integrable (fun w=>kernel (coord u w)*zonal (coord v w)) sphere8Measure:=by
 have E:(fun w=>kernel (coord u w)*zonal (coord v w))=fun w=>1/16*(27*(coord v w)^2-3+9*pair u v w-(coord u w)^2):=by
  funext w;unfold kernel zonal pair;ring
 rw [E]
 exact (((((power_L1 v 2).const_mul 27).sub (integrable_const (3:ℝ))).add ((pair_L1 u v).const_mul 9)).sub (power_L1 u 2)).const_mul _
def axis(i:Fin 9):Ambient9:=EuclideanSpace.single i 1
lemma axis_unit(i:Fin 9):‖axis i‖=1:=by simp [axis,PiLp.norm_single]
lemma coord_axis(i:Fin 9)(w:Sphere8):coord (axis i) w=w.val i:=by simp [coord,axis,EuclideanSpace.inner_single_left]
lemma inner_axis(u:Ambient9)(i:Fin 9):inner ℝ u (axis i)=u i:=by rw [real_inner_comm];simp [axis,EuclideanSpace.inner_single_left]
def angleMode(c:Fin 9→ℝ)(u:Ambient9):ℝ:=∑i,c i*zonal (u i)

theorem actual_diag_branch(H2:∀u:Ambient9,‖u‖=1→mean (fun w=>(coord u w)^2)=1/9)
 (H4:∀u:Ambient9,‖u‖=1→mean (fun w=>(coord u w)^4)=1/33)(u:Ambient9)(hu:‖u‖=1)(c:Fin 9→ℝ):
 mean (fun w=>kernel (coord u w)*angleMode c w.val)=angleMode c u/99:=by
 have E:(fun w=>kernel (coord u w)*angleMode c w.val)=fun w=>∑i,c i*(kernel (coord u w)*zonal (coord (axis i) w)):=by
  funext w;unfold angleMode;rw [mul_sum];apply sum_congr rfl;intro i _;rw [coord_axis];ring
 have A:mean (fun w=>kernel (coord u w)*angleMode c w.val)=∑i,c i*mean (fun w=>kernel (coord u w)*zonal (coord (axis i) w)):=by
  rw [E];unfold mean
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul];rw [Finset.sum_div];apply sum_congr rfl;intro i _;ring
  · intro i _;exact (kernelZ_L1 u (axis i)).const_mul _
 rw [A];simp_rw [actual_spin_two H2 H4 u _ hu (axis_unit _),inner_axis]
 unfold angleMode;rw [Finset.sum_div];apply sum_congr rfl;intro i _;ring
lemma tracefree_mode(c:Fin 9→ℝ)(H:∑i,c i=0)(u:Ambient9):angleMode c u=9/8*(∑i,c i*(u i)^2):=by
 calc angleMode c u=∑i,((9/8)*c i*(u i)^2-c i/8):=by unfold angleMode zonal;apply sum_congr rfl;intro i _;ring
      _=_:=by rw [sum_sub_distrib];simp_rw [mul_assoc,←mul_sum];rw [←Finset.sum_div,H];ring

def relative(i:Fin 9):ℝ:=if i.val<4 then 5 else -4
def externalQ(i:Fin 9):ℝ:=if i=0 then 1 else if i=1 then -1 else 0
lemma relative_trace:∑i:Fin 9,relative i=0:=by norm_num [relative,Fin.sum_univ_succ]
lemma externalQ_trace:∑i:Fin 9,externalQ i=0:=by norm_num [externalQ,Fin.sum_univ_succ]
lemma actual_relative_wave(u:Ambient9):angleMode relative u=9/8*(∑i:Fin 9,(if i.val<4 then 5 else -4)*(u i)^2):=tracefree_mode relative relative_trace u
lemma actual_external_wave(u:Ambient9):angleMode externalQ u=9/8*((u 0)^2-(u 1)^2):=by
 rw [tracefree_mode externalQ externalQ_trace];norm_num [externalQ,Fin.sum_univ_succ] <;> (try rfl) <;>ring

/-- Genuine order α′⁵ contact read of same-charge complex scalar external state,
with canonical Einstein tree prefactor κ² s⁴/(stu). -/
def stringRead5(κ s t u e:ℝ):ℝ:=κ^2*s^4/1024*((F s t u e-1-e^3*C3 s t u)/(e^5*(s*t*u)))
theorem actual_string5(κ s t u:ℝ)(H:s+t+u=0)(N:s*t*u≠0):
 Tendsto (stringRead5 κ s t u) (𝓝[≠] 0) (𝓝 (κ^2*zeta 5*s^4*(s^2+t^2+u^2)/1024)):=by
 have T:=(fifth_contact H N).const_mul (κ^2*s^4/1024)
 convert T using 1 <;> (try rfl) <;>ring

def gFive5(G5 a:ℝ):ℝ:= -(8*π*G5)*zeta 5*a^5/1024
/-- Selected flat high-energy conversion; angular eigenvalue measured above. -/
def flatShift(L G5 a h w:ℝ):ℝ:=gFive5 G5 a*vol5 L*(2*h/L)^12*flatRho10 (2*h/L)*w

theorem actual_physical_flat(L G5 a N R h w:ℝ)(HL:0<L)(HN:0<N)(Ha:0<a)(HR:0<R)(Hh:0<h)
 (D:π*L^3/(8*G5)=N^2/4)(HG:0<G5)(S:L^2=R*a):
 flatShift L G5 a h w= -zeta 5*h^18*w/(840*N^2*R^5):=by
 have B:π*L^3*4=N^2*(8*G5):=(div_eq_div_iff (by positivity:8*G5≠0) (by norm_num:(4:ℝ)≠0)).1 D
 have K:8*π*G5=4*π^2*L^3/N^2:=by apply (eq_div_iff (pow_ne_zero 2 HN.ne')).2;linear_combination -π*B
 unfold flatShift gFive5
 rw [actual_flatRho10 (by positivity),physical_vol5,K]
 calc _= -zeta 5*h^18*w*a^5/(840*N^2*L^10):=by field_simp [HL.ne',HN.ne',Real.pi_ne_zero] <;>ring
      _=_:=by rw [show L^10=(R*a)^5 by rw [←S];ring];field_simp [HN.ne',HR.ne',Ha.ne'] <;>ring

theorem two_physical_branches(L G5 a N R h:ℝ)(HL:0<L)(HN:0<N)(Ha:0<a)(HR:0<R)(Hh:0<h)
 (D:π*L^3/(8*G5)=N^2/4)(HG:0<G5)(S:L^2=R*a):
 flatShift L G5 a h (14/9)= -zeta 5*h^18/(540*N^2*R^5)∧
 flatShift L G5 a h (1/99)= -zeta 5*h^18/(83160*N^2*R^5):=by
 constructor <;> rw [actual_physical_flat _ _ _ _ _ _ _ HL HN Ha HR Hh D HG S] <;>
 field_simp [HN.ne',HR.ne'] <;>ring
#print axioms actual_diag_branch
#print axioms actual_relative_wave
#print axioms actual_external_wave
#print axioms actual_string5
#print axioms actual_physical_flat
#print axioms two_physical_branches
end AdS5CFT4.Protected.D4R4Angular
