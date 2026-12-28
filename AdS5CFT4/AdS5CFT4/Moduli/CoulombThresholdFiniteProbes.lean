import AdS5CFT4.Moduli.CoulombThresholdDirection
/-! Twenty-one genuine real scalar source polarizations suffice to
read a single isolated threshold's unoriented displacement axis.
The positive square root of the inclusive weight is a quadratic
form, so its six diagonal and fifteen off-diagonal entries are
recovered by these probes. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Finset
open scoped BigOperators
def basisProbe(i:Fin 6):RealSix:=fun j=>if i=j then 1 else 0
def probePair(i j:Fin 6):RealSix:=basisProbe i+basisProbe j
lemma probe_dot(v:RealSix)(i:Fin 6):dot v (basisProbe i)=v i:=by
 unfold dot basisProbe
 simp [mul_ite]
lemma probe_pair_dot(v:RealSix)(i j:Fin 6):dot v (probePair i j)=v i+v j:=by
 unfold probePair
 unfold dot
 simp only [Pi.add_apply,mul_add,sum_add_distrib]
 exact congrArg₂ (·+·) (probe_dot v i) (probe_dot v j)
lemma equal_weight_dot{d e:RealSix}(hd:d≠0)(he:e≠0)(u:RealSix)
 (E:transverseWeight d u=transverseWeight e u):
 (dot (unitD d) u)^2=(dot (unitD e) u)^2:=by
 have D:0≤massSq (orthPart d u):=sum_nonneg fun _ _=>sq_nonneg _
 have F:0≤massSq (orthPart e u):=sum_nonneg fun _ _=>sq_nonneg _
 have H:massSq (orthPart d u)=massSq (orthPart e u):=
  (sq_eq_sq₀ D F).mp E
 rw [orthPart_sq hd,orthPart_sq he] at H
 linarith only [H]
theorem recover_normal_outer{d e:RealSix}(hd:d≠0)(he:e≠0)
 (diag:∀i:Fin 6,transverseWeight d (basisProbe i)=transverseWeight e (basisProbe i))
 (pair:∀i j:Fin 6,i<j→transverseWeight d (probePair i j)=transverseWeight e (probePair i j)):
 ∀i j:Fin 6,unitD d i*unitD d j=unitD e i*unitD e j:=by
 have H(i:Fin 6):(unitD d i)^2=(unitD e i)^2:=by
  have E:=equal_weight_dot hd he _ (diag i)
  rwa [probe_dot,probe_dot] at E
 have P(i j:Fin 6)(ij:i<j):unitD d i*unitD d j=unitD e i*unitD e j:=by
  have E:=equal_weight_dot hd he _ (pair i j ij)
  rw [probe_pair_dot,probe_pair_dot] at E
  nlinarith only [H i,H j,E]
 intro i j
 rcases lt_trichotomy i j with L|E|L
 · exact P i j L
 · subst j;simpa [pow_two] using H i
 · rw [mul_comm (unitD d i),mul_comm (unitD e i)]
   exact P j i L
theorem recover_line_21{d e:RealSix}(hd:d≠0)(he:e≠0)
 (diag:∀i:Fin 6,transverseWeight d (basisProbe i)=transverseWeight e (basisProbe i))
 (pair:∀i j:Fin 6,i<j→transverseWeight d (probePair i j)=transverseWeight e (probePair i j)):
 ∃c:ℝ,c≠0 ∧ ∀I:Fin 6,d I=c*e I:=by
 have H:=recover_normal_outer hd he diag pair
 apply recover_root_line hd he
 intro u
 rw [transverseWeight_formula hd,transverseWeight_formula he]
 have E:(dot (unitD d) u)^2=(dot (unitD e) u)^2:=by
  unfold dot
  simp only [pow_two,sum_mul,mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  calc
   _=(unitD d i*unitD d j)*(u i*u j):=by ring
   _=(unitD e i*unitD e j)*(u i*u j):=by rw [H]
   _=_:=by ring
 rw [E]
#print axioms recover_normal_outer
#print axioms recover_line_21
end AdS5CFT4.Moduli.CoulombThreshold
