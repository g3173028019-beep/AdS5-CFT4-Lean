import AdS5CFT4.Protected.BKSPurePairFlavorChart
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_right)
open scoped Classical BigOperators
variable {N:ℕ}
lemma actual_bks_joint_mark_pair(a b:Fin 2)(h:a≠b)(p q:ℕ)(e f:Ix N)(W:BKSOne N):
 Gaussian.inner (pureTrace N a (q+1)*pureTrace N b p) (X (a,e)*firstMark a f q*bksTag b W)=Gaussian.inner (pureTrace N a (q+1)) (X (a,e)*firstMark a f q)*Gaussian.inner (pureTrace N b p) (bksTag b W):=by
 have H:=actual_bks_sep_tagged a b h (bksOneTrace N (q+1)) (X e*bksOneFirst N q f) (bksOneTrace N p) W
 simpa only [map_mul,bksTag_oneTrace,bksTag_X,bksTag_oneFirst] using H
theorem actual_bks_joint_mark_sum(hN:2≤N)(a b:Fin 2)(h:a≠b)(p q:ℕ)(W:Ix N→Ix N→BKSOne N):
 Gaussian.inner (pureTrace N a (q+1)*pureTrace N b p) (∑e:Ix N,∑f:Ix N,X (a,e)*firstMark a f q*bksTag b (W e f))=
 (Gaussian.inner (pureTrace N a (q+1)) (pureTrace N a (q+1))/((N:ℂ)^2-1))*Gaussian.inner (pureTrace N b p) (∑e:Ix N,∑f:Ix N,C (literalColorProj e.1 e.2 f.1 f.2)*bksTag b (W e f)):=by
 let A:=pureTrace N a (q+1)
 let B:=pureTrace N b p
 let w:=Gaussian.inner A A/((N:ℂ)^2-1)
 have H(e f:Ix N):Gaussian.inner (A*B) (X (a,e)*firstMark a f q*bksTag b (W e f))=(w*literalColorProj e.1 e.2 f.1 f.2)*Gaussian.inner B (bksTag b (W e f)):=by
   rw [show Gaussian.inner (A*B) (X (a,e)*firstMark a f q*bksTag b (W e f))=Gaussian.inner A (X (a,e)*firstMark a f q)*Gaussian.inner B (bksTag b (W e f)) from actual_bks_joint_mark_pair a b h p q e f _]
   rcases e with ⟨i,j⟩;rcases f with ⟨u,v⟩
   unfold A w
   rw [actual_mark_product_pair hN a q i j u v]
 calc
  _=∑e:Ix N,∑f:Ix N,(w*literalColorProj e.1 e.2 f.1 f.2)*Gaussian.inner B (bksTag b (W e f)):=by
    rw [inner_sum_right];apply sum_congr rfl;intro e _;rw [inner_sum_right];apply sum_congr rfl;intro f _;exact H e f
  _=w*(∑e:Ix N,∑f:Ix N,literalColorProj e.1 e.2 f.1 f.2*Gaussian.inner B (bksTag b (W e f))):=by
    simp only [mul_sum];apply sum_congr rfl;intro e _;apply sum_congr rfl;intro f _;ring
  _=_:=by rw [inner_sum_right];simp_rw [inner_sum_right,inner_const_mul_actual_right];rfl
lemma bks_diag_unit_poly:(∑f:Ix N,(if f.1=f.2 then (1:Poly 2 N) else 0)•(E (d f):Mat N (Poly 2 N)))=1:=by
 have H(f:Ix N):trace (E f*(1:Mat N (Poly 2 N)))=if f.1=f.2 then 1 else 0:=by rw [Matrix.trace_mul_comm,traceE];simp [Matrix.one_apply,eq_comm]
 simpa only [H] using dualRead (1:Mat N (Poly 2 N))
theorem actual_bks_projector_linear(e:Ix N)(L:Mat N (Poly 2 N)→ₗ[Poly 2 N]Poly 2 N)(hL:L 1=0):
 (∑f:Ix N,C (literalColorProj e.1 e.2 f.1 f.2)*L (E (d f)))=L (E (d e)):=by
 have H(f:Ix N):(if e.1=f.1∧e.2=f.2 then (1:ℂ) else 0)=if e=f then 1 else 0:=by
   by_cases h:e=f
   · subst f;simp
   · have D:¬(e.1=f.1∧e.2=f.2):=fun q=>h (Prod.ext q.1 q.2)
     simp [D,h]
 unfold literalColorProj
 simp_rw [H,map_sub,sub_mul,sum_sub_distrib]
 have A:(∑f:Ix N,C (if e=f then (1:ℂ) else 0)*L (E (d f)))=L (E (d e)):=by simp [apply_ite,ite_mul,eq_comm]
 have Z:(∑f:Ix N,C (if e.1=e.2∧f.1=f.2 then (N:ℂ)⁻¹ else 0)*L (E (d f)))=0:=by
   by_cases h:e.1=e.2
   · simp only [h,true_and]
     have T(f:Ix N):C (if f.1=f.2 then (N:ℂ)⁻¹ else 0)*L (E (d f))=C ((N:ℂ)⁻¹)*L ((if f.1=f.2 then (1:Poly 2 N) else 0)•E (d f)):=by
       by_cases q:f.1=f.2 <;>simp [q]
     simp_rw [T,←mul_sum]
     rw [←map_sum,bks_diag_unit_poly,hL,mul_zero]
   · simp [h]
 rw [A,Z,sub_zero]
#print axioms actual_bks_joint_mark_sum
#print axioms actual_bks_projector_linear
end AdS5CFT4.Protected.TwoLoopBPS
