import AdS5CFT4.Perturbative.DualGrassmannClosure
/-! # Genuine module-valued dual super-incidence under inversion.
The θ and η entries are arbitrary complex-module elements, in
particular the actual quotient of external odd generators by the eight
supermomentum forms that annihilate the MHV numerator. The inverted
difference remains the transformed chiral spinor times the transformed
η. This is an incidence identity, not a claim about a distributional
Jacobian for the momentum/supermomentum delta functions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Matrix Finset AdS5CFT4.SUSY
open scoped Matrix
section ModuleAction
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
def act (A:Mat) (θ:Fin 2→V):Fin 2→V:=fun i=>∑ j,A i j•θ j
theorem act_sub_vector (A:Mat) (X Y:Fin 2→V):act A (X-Y)=act A X-act A Y:=by
  funext i
  simp [act,Pi.sub_apply,smul_sub,sum_sub_distrib]
theorem act_sub_matrix (A B:Mat) (X:Fin 2→V):act (A-B) X=act A X-act B X:=by
  funext i
  simp [act,Matrix.sub_apply,sub_smul,sum_sub_distrib]
theorem act_neg_matrix (A:Mat) (X:Fin 2→V):act (-A) X= -act A X:=by
  funext i
  simp [act,Matrix.neg_apply,neg_smul,sum_neg_distrib]
theorem act_mul_matrix (A B:Mat) (X:Fin 2→V):act (A*B) X=act A (act B X):=by
  funext i
  simp [act,Matrix.mul_apply,Fin.sum_univ_two,add_smul,mul_smul,smul_add]
  abel
theorem act_spin (A:Mat) (u:Weyl) (η:V):
    act A (fun i=>u i•η)=fun i=>(A*ᵥu) i•η:=by
  funext i
  simp [act,Matrix.mulVec,dotProduct,Fin.sum_univ_two,add_smul,mul_smul]
def contract (v:Weyl) (X:Fin 2→V):V:=∑ j,v j•X j
theorem act_rank_one (u v:Weyl) (X:Fin 2→V):act (mom u v) X=fun i=>u i•contract v X:=by
  funext i
  simp [act,contract,mom,Matrix.vecMulVec,Fin.sum_univ_two,mul_smul,smul_add]
theorem inverse_incidence (A B:Mat) (u v:Weyl) {X Y:Fin 2→V} (η:V)
    (HA:A.det≠0) (HB:B.det≠0) (E:A-B=mom u v)
    (H:X-Y=fun i=>u i•η):
    act A⁻¹ X-act B⁻¹ Y=fun i=>invU A u i•(η-contract v (act B⁻¹ Y)):=by
  calc
    _=act A⁻¹ (X-Y)+act (A⁻¹-B⁻¹) Y:=by rw [act_sub_vector,act_sub_matrix];abel
    _=act A⁻¹ (fun i=>u i•η)-act (A⁻¹*(mom u v)*B⁻¹) Y:=by
      rw [H,inverse_difference A B HA HB,E,act_neg_matrix,sub_eq_add_neg]
    _=_:=by
      rw [act_mul_matrix,act_mul_matrix,act_rank_one,act_spin,act_spin]
      funext i
      simp [invU,Pi.sub_apply,smul_sub]
def thetaInv {n:ℕ} (p:Polygon n) (θ:ℕ→Fin 2→V) (i:ℕ):Fin 2→V:=act (p.x i)⁻¹ (θ i)
def etaInv {n:ℕ} (p:Polygon n) (θ:ℕ→Fin 2→V) (η:ℕ→V) (i:ℕ):V:=
    η i-contract (p.v i) (thetaInv p θ (i+1))
theorem inverse_closure {n:ℕ} (p:Polygon n) (θ:ℕ→Fin 2→V) (H:θ n=θ 0):
    thetaInv p θ n=thetaInv p θ 0:=by unfold thetaInv;rw [p.closed,H]
theorem inverse_super_edge {n:ℕ} (p:Polygon n) (θ:ℕ→Fin 2→V) (η:ℕ→V)
    (H:∀i≤n,(p.x i).det≠0) (i:ℕ) (I:i<n)
    (E:θ i-θ (i+1)=fun α=>p.u i α•η i):
    thetaInv p θ i-thetaInv p θ (i+1)=fun α=>(inversePolygon p H).u i α•etaInv p θ η i:=by
  exact inverse_incidence (p.x i) (p.x (i+1)) (p.u i) (p.v i) (η i)
    (H i I.le) (H (i+1) (by omega)) (p.edge i I) E
end ModuleAction
/-- Specialization to the existing actual external odd generators
modulo the Ward forms, for every one of their four R-flavors. -/
theorem actual_inverted_theta {n:ℕ} (N:0<n) (u v:Fin n→Weyl) (base:Mat)
    (P:∀α d,Ward.totalP u v α d=0) (θ₀:Fin 2→Fin 4→QLeg u)
    (H:∀i≤n,((fromWard N u v base P).x i).det≠0) (a:Fin 4) (i:ℕ) (I:i<n):
    let p:=fromWard N u v base P
    let θ:=fun j α=>theta N u θ₀ j α a
    let η:=fun j=>extendEta N u j a
    thetaInv p θ n=thetaInv p θ 0 ∧
    thetaInv p θ i-thetaInv p θ (i+1)=fun α=>(inversePolygon p H).u i α•etaInv p θ η i:=by
  dsimp only
  constructor
  · apply inverse_closure
    funext α
    exact congrFun (congrFun (theta_closed N u θ₀) α) a
  · apply inverse_super_edge (fromWard N u v base P) _ _ H i I
    funext α
    exact theta_edge N u θ₀ i α a
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.inverse_incidence
#print axioms AdS5CFT4.Perturbative.Dual.actual_inverted_theta
