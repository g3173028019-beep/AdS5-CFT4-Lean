import AdS5CFT4.Protected.RAnomalySpinSix
/-! # Full symmetric triangle invariant from the actual vector and spinor actions
With the real two-form and the complex chiral-spinor orientation fixed in
the preceding module, the Pfaffian is one third of the spinor cubic trace.
Its full polarization does not require the three Hermitian sources to commute.
This statement concerns the anomaly invariant, not the full non-Abelian
consistent-anomaly descent. -/
noncomputable section
namespace AdS5CFT4.Protected.RAnomaly
open Matrix AdS5CFT4.SUSY.Scalar
def pf4 (A:R6) (i j k l:Fin 6):ℝ:=
 A i j * A k l - A i k * A j l + A i l * A j k
def pf6 (A:R6):ℝ:=
 A 0 1 * pf4 A 2 3 4 5 - A 0 2 * pf4 A 1 3 4 5 + A 0 3 * pf4 A 1 2 4 5
 - A 0 4 * pf4 A 1 2 3 5 + A 0 5 * pf4 A 1 2 3 4
def cubic (A:FourByFour):ℝ:=(Matrix.trace ((A*A)*A)).re
set_option maxHeartbeats 950000 in
theorem spinor_pf (p:Param):3 * pf6 (six p) = cubic (four p):=by
  simp only [cubic,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_four,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  simp [pf6,pf4,six,four,Complex.star_def]
  ring
def addP (p q:Param):Param:=⟨p.diagR+q.diagR,p.off+q.off⟩
theorem four_add (p q:Param):four (addP p q)=four p+four q:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [four,addP] <;> ring
theorem six_add (p q:Param):six (addP p q)=six p+six q:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [six,addP,Complex.add_re,Complex.add_im] <;> ring
def polar {α:Type*} [Add α] (f:α→ℝ) (A B C:α):ℝ:=
 f (A+B+C)-f (A+B)-f (A+C)-f (B+C)+f A+f B+f C
theorem spinor_polar (A B C:FourByFour):polar cubic A B C=
 3*((A*B*C).trace+(A*C*B).trace).re:=by
  have t1:(B*A*C).trace=(A*C*B).trace:=by exact (Matrix.trace_mul_cycle _ _ _).symm
  have t2:(C*A*B).trace=(A*B*C).trace:=by exact (Matrix.trace_mul_cycle _ _ _).symm
  have t3:(B*C*A).trace=(A*B*C).trace:=by exact Matrix.trace_mul_cycle _ _ _
  have t4:(C*B*A).trace=(A*C*B).trace:=by exact Matrix.trace_mul_cycle _ _ _
  simp only [polar,cubic,add_mul,mul_add,Matrix.trace_add,Complex.add_re,t1,t2,t3,t4]
  ring
/-- Any three sources, including mutually noncommuting ones. The two sides
are the ordinary mixed Pfaffian coefficient and the chiral symmetrized trace. -/
theorem full_invariant (p q r:Param):
 polar pf6 (six p) (six q) (six r)=
 ((four p*four q*four r).trace+(four p*four r*four q).trace).re:=by
  have hp (s:Param):pf6 (six s)=cubic (four s)/3:=by linarith [spinor_pf s]
  have h:=spinor_polar (four p) (four q) (four r)
  simp only [polar,←six_add,hp,four_add]
  unfold polar at h
  linarith
/-- Coverage explicitly quantifies all physical, traceless Hermitian sources. -/
theorem full_sources (A B C:FourByFour) (hA:A.IsHermitian) (hB:B.IsHermitian)
 (hC:C.IsHermitian) (zA:A.trace=0) (zB:B.trace=0) (zC:C.trace=0):
 polar pf6 (six (coordinates A)) (six (coordinates B)) (six (coordinates C))=
 ((A*B*C).trace+(A*C*B).trace).re:=by
 simpa only [covers hA zA,covers hB zB,covers hC zC] using
   full_invariant (coordinates A) (coordinates B) (coordinates C)
end AdS5CFT4.Protected.RAnomaly
#print axioms AdS5CFT4.Protected.RAnomaly.spinor_pf
#print axioms AdS5CFT4.Protected.RAnomaly.full_sources
