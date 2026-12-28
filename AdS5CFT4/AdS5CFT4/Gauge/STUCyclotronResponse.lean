import AdS5CFT4.Gauge.STUCyclotronWard
import Mathlib.Topology.Algebra.Field
/-! Three-current magnetohydrodynamic cyclotron response at weak
external magnetic fields. The Lorentz force and electric field
come from the original sources in STUCyclotronWard. The local
constitutive law and single homogeneous momentum variable are
explicit leading derivative hydrodynamic inputs (not full finite
magnetic-field bulk equation or all QNM). -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCyclotron
open Complex Matrix Finset Filter
open scoped BigOperators Topology
abbrev Conductivity:=Matrix (Fin 3) (Fin 3) ℝ
def realApply(S:Conductivity)(B:RVec):RVec:=fun i=>∑j:Fin 3,S i j*B j
def cApply(S:Conductivity)(E:ZVec):ZVec:=fun i=>∑j:Fin 3,(S i j:ℂ)*E j
def hall(S:Conductivity)(B:RVec):RVec:=realApply S B
def damping(S:Conductivity)(B:RVec):ℝ:=∑i:Fin 3,B i*hall S B i
def cyclotron(n B:RVec):ℝ:=∑i:Fin 3,n i*B i
def packed(S:Conductivity)(n B:RVec):ZVec:=fun i=>(n i:ℂ)-Complex.I*(hall S B i:ℂ)
def electEff(E:ZVec)(B:RVec)(v:ℂ):ZVec:=fun i=>E i-Complex.I*(B i:ℂ)*v
def constitutive(S:Conductivity)(n B:RVec)(E:ZVec)(v:ℂ):ZVec:=fun i=>(n i:ℂ)*v+cApply S (electEff E B v) i
def denominator(S:Conductivity)(n B:RVec)(w:ℝ)(s:ℂ):ℂ:=
  (w:ℂ)*s+(damping S B:ℂ)+Complex.I*(cyclotron n B:ℂ)
def driving(S:Conductivity)(n B:RVec)(E:ZVec):ℂ:=∑i:Fin 3,packed S n B i*E i

theorem actual_constitutive(S:Conductivity)(n B:RVec)(E:ZVec)(v:ℂ)(i:Fin 3):
    constitutive S n B E v i=cApply S E i+packed S n B i*v:=by
  norm_num [constitutive,electEff,cApply,packed,hall,realApply,Fin.sum_univ_three,
    Complex.ofReal_add,Complex.ofReal_mul]
  ring
theorem dot_sigma_comm(S:Conductivity)(B:RVec)(E:ZVec)(sym:∀i j,S i j=S j i):
    dot B (cApply S E)=dot (hall S B) E:=by
  norm_num [dot,cApply,hall,realApply,Fin.sum_univ_three,Complex.ofReal_add,Complex.ofReal_mul]
  rw [sym 1 0,sym 2 0,sym 2 1]
  ring

theorem actual_driving(S:Conductivity)(n B:RVec)(E:ZVec):
    driving S n B E=dot n E-Complex.I*dot (hall S B) E:=by
  norm_num [driving,packed,dot,Fin.sum_univ_three];ring

theorem actual_momentum_row(S:Conductivity)(n B:RVec)(E:ZVec)(w:ℝ)(s v:ℂ)
    (sym:∀i j,S i j=S j i):
    (w:ℂ)*s*v-allForce E (constitutive S n B E v) B n=
      denominator S n B w s*v-driving S n B E:=by
  rw [actual_total_force,actual_driving]
  have H:dot B (constitutive S n B E v)=
      dot (hall S B) E+((cyclotron n B:ℂ)-Complex.I*(damping S B:ℂ))*v:=by
    unfold dot
    simp_rw [actual_constitutive]
    norm_num [cApply,packed,hall,realApply,cyclotron,damping,Fin.sum_univ_three,
      Complex.ofReal_add,Complex.ofReal_mul]
    rw [sym 1 0,sym 2 0,sym 2 1]
    ring
  rw [H]
  unfold denominator;ring_nf
  rw [Complex.I_sq]
  ring

def velocity(S:Conductivity)(n B:RVec)(E:ZVec)(w:ℝ)(s:ℂ):ℂ:=
  driving S n B E/denominator S n B w s
def response(S:Conductivity)(n B:RVec)(w:ℝ)(s:ℂ)(i j:Fin 3):ℂ:=
  (S i j:ℂ)+packed S n B i*packed S n B j/denominator S n B w s

theorem actual_response_unique(S:Conductivity)(n B:RVec)(E:ZVec)(w:ℝ)(s v:ℂ)
    (sym:∀i j,S i j=S j i)(D:denominator S n B w s≠0):
    (w:ℂ)*s*v=allForce E (constitutive S n B E v) B n↔
      v=velocity S n B E w s:=by
  rw [←sub_eq_zero,actual_momentum_row S n B E w s v sym,sub_eq_zero]
  unfold velocity
  rw [eq_div_iff D,mul_comm v]

theorem actual_current_tensor(S:Conductivity)(n B:RVec)(E:ZVec)(w:ℝ)(s:ℂ)(i:Fin 3):
    constitutive S n B E (velocity S n B E w s) i=
      ∑j:Fin 3,response S n B w s i j*E j:=by
  rw [actual_constitutive]
  unfold cApply velocity driving response
  simp only [Fin.sum_univ_three]
  ring

theorem denominator_positive_real(S:Conductivity)(n B:RVec)(w:ℝ)(s:ℂ)
    (wp:0<w)(D:0<damping S B)(sr:0≤s.re):
    0<(denominator S n B w s).re:=by
  norm_num [denominator,Complex.mul_re]
  positivity

def pole(S:Conductivity)(n B:RVec)(w:ℝ):ℂ:=
  -((damping S B:ℂ)+Complex.I*(cyclotron n B:ℂ))/(w:ℂ)

theorem denominator_factor(S:Conductivity)(n B:RVec)(w:ℝ)(s:ℂ)(wp:0<w):
    denominator S n B w s=(w:ℂ)*(s-pole S n B w):=by
  unfold pole denominator
  field_simp [Complex.ofReal_ne_zero.mpr wp.ne'] <;>ring

theorem actual_cyclotron_pole(S:Conductivity)(n B:RVec)(w:ℝ)(wp:0<w)(D:0<damping S B):
    denominator S n B w (pole S n B w)=0 ∧
      (pole S n B w).re= -damping S B/w ∧
      (pole S n B w).im= -cyclotron n B/w ∧
      (pole S n B w).re<0:=by
  constructor
  · rw [denominator_factor S n B w _ wp];ring
  · unfold pole
    norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    have R:-(damping S B*w)/(w*w)= -damping S B/w:=by field_simp [wp.ne']
    have I:-(cyclotron n B*w)/(w*w)= -cyclotron n B/w:=by field_simp [wp.ne']
    rw [R,I]
    exact ⟨rfl,rfl,div_neg_of_neg_of_pos (neg_neg_of_pos D) wp⟩

theorem physical_nonremovable(S:Conductivity)(n B:RVec)(w:ℝ)(wp:0<w)(D:0<damping S B):
    ∃i:Fin 3,packed S n B i^2/(w:ℂ)≠0 ∧
      Tendsto (fun s:ℂ=>(s-pole S n B w)*response S n B w s i i)
        (𝓝[≠] pole S n B w) (𝓝 (packed S n B i^2/(w:ℂ))):=by
  have H:∃i:Fin 3,hall S B i≠0:=by
    by_contra! H
    unfold damping at D
    simp [H] at D
  obtain ⟨i,I⟩:=H
  have P:packed S n B i≠0:=by
    intro Z
    have A:=congrArg Complex.im Z
    norm_num [packed] at A
    exact I A
  refine ⟨i,div_ne_zero (pow_ne_zero _ P) (Complex.ofReal_ne_zero.mpr wp.ne'),?_⟩
  let s0:=pole S n B w
  have C:ContinuousAt (fun s:ℂ=>(s-s0)*(S i i:ℂ)+packed S n B i^2/(w:ℂ)) s0:=by fun_prop
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=({s0}:Set ℂ)ᶜ))
  simp only [sub_self,zero_mul,zero_add] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have sn:s-s0≠0:=sub_ne_zero.mpr hs
  unfold response
  rw [denominator_factor S n B w s wp]
  change _=(s-s0)*((S i i:ℂ)+packed S n B i*packed S n B i/((w:ℂ)*(s-s0))) -- equality orientation by congr'
  field_simp [sn,Complex.ofReal_ne_zero.mpr wp.ne'] <;>ring

#print axioms actual_momentum_row
#print axioms actual_response_unique
#print axioms actual_current_tensor
#print axioms actual_cyclotron_pole
#print axioms physical_nonremovable
end AdS5CFT4.Gauge.STUCyclotron
