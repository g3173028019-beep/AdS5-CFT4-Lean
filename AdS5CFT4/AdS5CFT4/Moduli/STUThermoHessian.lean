import AdS5CFT4.Moduli.STUThermoState
/-! True thermodynamic directions that are lost in the equal-charge
RN restriction. Hold the physical entropy and total R charge fixed,
vary arbitrary independent three Cartan charges. All derivatives act
on the full positive STU state function, not on its equal-charge
submanifold. This is a local thermodynamic, not dynamical, criterion. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real
def part(s j v t:ℝ):ℝ:=s^2+(j+t*v)^2
def alpha(s j v t:ℝ):ℝ:=2*(j+t*v)*v/part s j v t
def beta(s j v t:ℝ):ℝ:=2*v^2*(s^2-(j+t*v)^2)/(part s j v t)^2
def energyPath(s j:ℝ)(v:Charge)(t:ℝ):ℝ:=energy0 s (fun i=>j+t*v i)
def alphaSum(s j:ℝ)(v:Charge)(t:ℝ):ℝ:=(alpha s j (v 0) t+alpha s j (v 1) t+alpha s j (v 2) t)/3
def betaSum(s j:ℝ)(v:Charge)(t:ℝ):ℝ:=(beta s j (v 0) t+beta s j (v 1) t+beta s j (v 2) t)/3
theorem part_pos {s:ℝ}(sp:0<s)(j v t:ℝ):0<part s j v t:=by unfold part;positivity
theorem part_jet(s j v t:ℝ):HasDerivAt (part s j v) (2*(j+t*v)*v) t:=by
  apply (((((hasDerivAt_id t).mul_const v).const_add j).pow 2).const_add (s^2)).congr_deriv
  simp only [id_eq];ring
theorem actual_alpha {s:ℝ}(sp:0<s)(j v t:ℝ):
    HasDerivAt (fun z=>log (part s j v z)) (alpha s j v t) t:=
  (part_jet s j v t).log (part_pos sp j v t).ne'
theorem actual_beta {s:ℝ}(sp:0<s)(j v t:ℝ):
    HasDerivAt (alpha s j v) (beta s j v t) t:=by
  have n:=((((hasDerivAt_id t).mul_const v).const_add j).const_mul 2).mul_const v
  apply (n.div (part_jet s j v t) (part_pos sp j v t).ne').congr_deriv
  unfold beta
  simp only [id_eq]
  field_simp [(part_pos sp j v t).ne']
  unfold part;ring
theorem actual_energy_jet {s:ℝ}(sp:0<s)(j:ℝ)(v:Charge)(t:ℝ):
    HasDerivAt (energyPath s j v) (energyPath s j v t*alphaSum s j v t) t:=by
  apply ((((((actual_alpha sp j (v 0) t).add (actual_alpha sp j (v 1) t)).add
    (actual_alpha sp j (v 2) t)).sub_const (2*log s)).div_const 3).exp).congr_deriv
  unfold energyPath energy0 alphaSum part
  simp only [Pi.add_apply]
theorem actual_alphaSum {s:ℝ}(sp:0<s)(j:ℝ)(v:Charge)(t:ℝ):
    HasDerivAt (alphaSum s j v) (betaSum s j v t) t:=
  (((actual_beta sp j (v 0) t).add (actual_beta sp j (v 1) t)).add (actual_beta sp j (v 2) t)).div_const 3
theorem actual_hessian {s:ℝ}(sp:0<s)(j:ℝ)(v:Charge)(t:ℝ):
    HasDerivAt (deriv (energyPath s j v))
      (energyPath s j v t*(alphaSum s j v t^2+betaSum s j v t)) t:=by
  have eq:deriv (energyPath s j v)=fun z=>energyPath s j v z*alphaSum s j v z:=
    funext (fun z=>(actual_energy_jet sp j v z).deriv)
  rw [eq]
  apply ((actual_energy_jet sp j v t).fun_mul (actual_alphaSum sp j v t)).congr_deriv
  ring
theorem equal_fixed_total_hessian {s:ℝ}(sp:0<s)(j:ℝ)(v:Charge)(hz:v 0+v 1+v 2=0):
    deriv (energyPath s j v) 0=0 ∧
    deriv (deriv (energyPath s j v)) 0=
      energy0 s (fun _=>j)*(2*(s^2-j^2)*(v 0^2+v 1^2+v 2^2)/(3*(s^2+j^2)^2)):=by
  have e:alphaSum s j v 0=0:=by
    unfold alphaSum alpha part
    simp only [zero_mul,add_zero]
    field_simp [show s^2+j^2≠0 by positivity]
    linear_combination 2*j*hz
  have b:betaSum s j v 0=2*(s^2-j^2)*(v 0^2+v 1^2+v 2^2)/(3*(s^2+j^2)^2):=by
    unfold betaSum beta part
    simp only [zero_mul,add_zero]
    field_simp [show s^2+j^2≠0 by positivity] <;>ring
  constructor
  · rw [(actual_energy_jet sp j v 0).deriv,e,mul_zero]
  · rw [(actual_hessian sp j v 0).deriv,e,b]
    simp [energyPath]
theorem equal_instability {h q L:ℝ}(hp:0<h)(lp:0<L)(h1:h^2<q)(h2:q<2*h^2)
    (v:Charge)(hz:v 0+v 1+v 2=0)(hv:0<v 0^2+v 1^2+v 2^2):
    0<Temp (fun _=>q) L h ∧
    deriv (deriv (energyPath (entropy0 (fun _=>q) h) (j0 (fun _=>q) h 0) v)) 0<0:=by
  let Q:Charge:=fun _=>q
  have qp:∀i:Fin 3,0≤Q i:=fun i=>(lt_of_le_of_lt (sq_nonneg h) h1).le
  have sp:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  have m:=state_relation (Q:=Q) hp qp 0
  have E:entropy0 Q h^2=horizonM Q h*h^2:=by
    unfold entropy0 horizonM
    rw [sq_sqrt (Ppos hp qp).le]
    field_simp [hp.ne']
  have d:entropy0 Q h^2-j0 Q h 0^2=horizonM Q h*(h^2-q):=by
    unfold B Q at m
    -- q_i and h² are independent charge and radial parameters.
    linear_combination 2*E-m
  refine ⟨equal_temperature_sign lp hp (qp 0) h2,?_⟩
  change deriv (deriv (energyPath (entropy0 Q h) (j0 Q h 0) v)) 0<0
  rw [(equal_fixed_total_hessian sp _ v hz).2,d]
  have hn:horizonM Q h*(h^2-q)<0:=mul_neg_of_pos_of_neg (horizonM_pos hp qp) (sub_neg.mpr h1)
  have fp:0< 3*(entropy0 Q h^2+j0 Q h 0^2)^2:=by positivity
  unfold energy0
  exact mul_neg_of_pos_of_neg (exp_pos _) (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hn) hv) fp)
#print axioms actual_energy_jet
#print axioms actual_hessian
#print axioms equal_fixed_total_hessian
#print axioms equal_instability
end AdS5CFT4.Moduli.STU
