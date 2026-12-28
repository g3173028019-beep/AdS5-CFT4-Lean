import AdS5CFT4.Moduli.CoulombThresholdDictionary
/-! Genuine real six-scalar transverse projector for one separated
color root. The longitudinal scalar is the eaten gauge mode, whereas
the physical five complex scalar modes all have the W mass. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce Finset
open scoped BigOperators
def orthPart(d u:RealSix):RealSix:=fun I=>u I-unitD d I*dot (unitD d) u
lemma symmetric_dot{ι:Type*}[Fintype ι](u v:ι→ℝ):dot u v=dot v u:=by
 unfold dot;apply sum_congr rfl;intro i _;ring
lemma dot_self_mass(u:RealSix):dot u u=massSq u:=by
 unfold dot massSq;apply sum_congr rfl;intro i _;ring
theorem orthPart_transverse{d:RealSix}(hd:d≠0)(u:RealSix):dot (unitD d) (orthPart d u)=0:=by
 unfold dot orthPart
 simp only [mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul,dot_self_mass]
 have E:(∑I:Fin 6,unitD d I*unitD d I)=1:=unitD_sq hd
 rw [E]
 simp [dot]
theorem orthPart_sq{d:RealSix}(hd:d≠0)(u:RealSix):
 massSq (orthPart d u)=massSq u-(dot (unitD d) u)^2:=by
 unfold massSq orthPart
 have Q(I:Fin 6): (u I-unitD d I*dot (unitD d) u)^2=u I^2-(u I*unitD d I)*(2*dot (unitD d) u)+(unitD d I)^2*(dot (unitD d) u)^2:=by ring
 simp only [Q,sum_add_distrib,sum_sub_distrib,←sum_mul]
 have E:(∑I:Fin 6,unitD d I^2)=1:=by rw [←massSq,←dot_self_mass,unitD_sq hd]
 have F:(∑I:Fin 6,u I*unitD d I)=dot (unitD d) u:=symmetric_dot _ _
 rw [F,E]
 ring
theorem orthPart_kernel{d:RealSix}(hd:d≠0)(u:RealSix):
 orthPart d u=0 ↔ ∃ c:ℝ,∀I:Fin 6,u I=c*d I:=by
 constructor
 · intro H
   refine ⟨dot (unitD d) u/Real.sqrt (massSq d),?_⟩
   intro I
   have J:=congrFun H I
   simp only [orthPart,Pi.zero_apply] at J
   change u I-(d I/Real.sqrt (massSq d))*dot (unitD d) u=0 at J
   rw [sub_eq_zero] at J
   rw [J]
   ring
 · rintro ⟨c,hc⟩
   have E:(dot (unitD d) u)=c*Real.sqrt (massSq d):=by
    unfold dot unitD
    simp_rw [hc,div_mul_eq_mul_div]
    have F:(∑I:Fin 6,d I*(c*d I))=c*massSq d:=by
     unfold massSq
     rw [mul_sum]
     apply sum_congr rfl;intro i _;ring
    rw [←sum_div,F]
    have D:Real.sqrt (massSq d)≠0:=(Real.sqrt_pos.mpr (mass_pos hd)).ne'
    field_simp [D]
    rw [Real.sq_sqrt (mass_pos hd).le]
   funext I
   simp only [orthPart,Pi.zero_apply,E,hc,unitD]
   field_simp [(Real.sqrt_pos.mpr (mass_pos hd)).ne']
   <;>ring
def transverseWeight(d u:RealSix):ℝ:=(massSq (orthPart d u))^2
theorem transverseWeight_formula{d:RealSix}(hd:d≠0)(u:RealSix):
 transverseWeight d u=(massSq u-(dot (unitD d) u)^2)^2:=by
 unfold transverseWeight
 rw [orthPart_sq hd]
theorem transverseWeight_zero{d:RealSix}(hd:d≠0)(u:RealSix):
 transverseWeight d u=0 ↔ ∃ c:ℝ,∀I:Fin 6,u I=c*d I:=by
 unfold transverseWeight
 rw [sq_eq_zero_iff]
 have E:(massSq (orthPart d u)=0)↔orthPart d u=0:=by
  constructor
  · intro H;by_contra C;exact massSq_ne_of_nonzero C H
  · intro H;rw [H];simp [massSq]
 rw [E,orthPart_kernel hd]
theorem recover_root_line{d e:RealSix}(hd:d≠0)(he:e≠0)
 (H:∀u:RealSix,transverseWeight d u=transverseWeight e u):
 ∃ c:ℝ,c≠0 ∧ ∀I:Fin 6,d I=c*e I:=by
 have Z:transverseWeight d d=0:=(transverseWeight_zero hd d).mpr ⟨1,by simp⟩
 rw [H] at Z
 obtain ⟨c,hc⟩:=(transverseWeight_zero he d).mp Z
 refine ⟨c,?_,hc⟩
 intro C
 subst c
 apply hd
 funext I
 simpa using hc I
#print axioms orthPart_kernel
#print axioms recover_root_line
end AdS5CFT4.Moduli.CoulombThreshold
