import AdS5CFT4.Gauge.RNVectorDrude
/-! Independent four-dimensional dynamical mixed boundary Maxwell
equation for weak gauging of the R-current. Lorentzian signature
(−,+,+,+), source coupling +A·J, Maxwell action −F²/(4e_b²),
therefore ∂_μF^{μν}+e_b²J^ν=0. The actual homogenous complex mode
has A_y=e^{st}a, electric field E_y=−∂_t A_y. The boundary
equation is computed from the true ordinary curl/metric raises,
rather than imposing an Ohmic pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.DynamicRCurrent
open Complex
open scoped Topology BigOperators
abbrev X4:=Fin 4→ℝ
def shift4(x:X4)(i:Fin 4)(t:ℝ):X4:=fun j=>if j=i then x j+t else x j
def part4(F:X4→ℂ)(x:X4)(i:Fin 4):ℂ:=deriv (fun t=>F (shift4 x i t)) 0
def ph(s:ℂ)(x:ℝ):ℂ:=Complex.exp (s*(x:ℂ))
def A(s a:ℂ)(x:X4)(j:Fin 4):ℂ:=if j=2 then ph s (x 0)*a else 0
def F(s a:ℂ)(x:X4)(i j:Fin 4):ℂ:=part4 (fun y=>A s a y j) x i-part4 (fun y=>A s a y i) x j
def η(i j:Fin 4):ℝ:=if i=j then if i=0 then -1 else 1 else 0
def Fup(s a:ℂ)(x:X4)(i j:Fin 4):ℂ:=
  ∑l:Fin 4,∑m:Fin 4,(η i l:ℝ)*(η j m:ℝ)*F s a x l m
def divergence(s a:ℂ)(x:X4)(j:Fin 4):ℂ:=
  ∑i:Fin 4,part4 (fun y=>Fup s a y i j) x i
def boundaryEq(eb2:ℝ)(s a J:ℂ)(x:X4)(j:Fin 4):ℂ:=
  divergence s a x j+(eb2:ℝ)*(if j=2 then ph s (x 0)*J else 0)
def eAmplitude(s a:ℂ):ℂ:= -s*a

theorem ph_jet(s:ℂ)(t:ℝ):HasDerivAt (ph s) (s*ph s t) t:=by
  unfold ph
  apply (((hasDerivAt_id' t).ofReal_comp.const_mul s).cexp).congr_deriv
  simp;ring

theorem actual_A_jet(s a:ℂ)(x:X4)(i j:Fin 4):
    part4 (fun y=>A s a y j) x i=if i=0∧j=2 then s*ph s (x 0)*a else 0:=by
  have T:HasDerivAt (ph s) (s*ph s (x 0)) (x 0+0):=by simpa using ph_jet s (x 0)
  have D:deriv (fun t=>ph s (x 0+t)*a) 0=s*ph s (x 0)*a:=
    ((T.comp_const_add (x 0) 0).mul_const a).deriv
  fin_cases i <;>fin_cases j <;>simp [part4,shift4,A,D]

theorem actual_Fup(s a:ℂ)(x:X4)(i j:Fin 4):
    Fup s a x i j=if i=0∧j=2 then ph s (x 0)*eAmplitude s a
      else if i=2∧j=0 then -(ph s (x 0)*eAmplitude s a) else 0:=by
  unfold Fup F
  simp_rw [actual_A_jet]
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_succ,η,eAmplitude] <;>ring

theorem actual_boundary(s a J:ℂ)(eb2:ℝ)(x:X4)(j:Fin 4):
    boundaryEq eb2 s a J x j=if j=2 then
      ph s (x 0)*(s*eAmplitude s a+(eb2:ℝ)*J) else 0:=by
  unfold boundaryEq divergence
  simp_rw [actual_Fup]
  have T:HasDerivAt (ph s) (s*ph s (x 0)) (x 0+0):=by simpa using ph_jet s (x 0)
  have D:deriv (fun t=>ph s (x 0+t)*eAmplitude s a) 0=
      s*ph s (x 0)*eAmplitude s a:=((T.comp_const_add (x 0) 0).mul_const _).deriv
  fin_cases j <;>simp [Fin.sum_univ_succ,part4,shift4,D] <;>ring

theorem actual_mixed_iff(s a σ:ℂ)(eb2:ℝ)(hs:s≠0)(ha:a≠0):
    (∀x j,boundaryEq eb2 s a (σ*eAmplitude s a) x j=0) ↔ s+(eb2:ℝ)*σ=0:=by
  have E:eAmplitude s a≠0:=by unfold eAmplitude;exact mul_ne_zero (neg_ne_zero.mpr hs) ha
  constructor
  · intro J
    have D:=J (fun _=>0) 2
    rw [actual_boundary] at D
    norm_num [ph] at D
    have H:(s+(eb2:ℝ)*σ)*eAmplitude s a=0:=by linear_combination D
    exact (mul_eq_zero.mp H).resolve_right E
  · intro H x j
    rw [actual_boundary]
    split_ifs <;>try rfl
    rw [←mul_assoc,←add_mul,H,zero_mul,mul_zero]

#print axioms actual_Fup
#print axioms actual_boundary
#print axioms actual_mixed_iff
end AdS5CFT4.Gauge.DynamicRCurrent
