import AdS5CFT4.Perturbative.QSCKonishiSymplecticTransfer
import AdS5CFT4.Perturbative.QSCKonishiHighAsymptotics

/-! The actual finite transfer is symplectic; therefore
the true asymptotic seed's pairing has a finite limit
equal to the constructed physical matrix's pairing.
No bound on the inverse of the limiting correction or
amplified error is needed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def sympPair(Q:Mat4):Mat4:=Qᵀ*physicalChi*Q

theorem sympPair_transpose(Q:Mat4):(sympPair Q)ᵀ= -sympPair Q:=by
  unfold sympPair
  rw [transpose_mul,transpose_mul,transpose_transpose,chi_transpose_exact]
  noncomm_ring

theorem sympPair_antisym(Q:Mat4)(i j:Fin 4):sympPair Q j i= -sympPair Q i j:=by
  exact congrFun (congrFun (sympPair_transpose Q) i) j

theorem sympPair_diag(Q:Mat4)(i:Fin 4):sympPair Q i i=0:=by
  linear_combination (1/2:ℂ)*sympPair_antisym Q i i

theorem sympPair_continuous:Continuous sympPair:=by
  have T:Continuous (fun Q:Mat4=>Qᵀ):=continuous_pi (fun a=>continuous_pi (fun b=>(continuous_apply a).comp (continuous_apply b)))
  exact (T.mul continuous_const).mul continuous_id

theorem physical_chain_symplectic(p:ℂ→Vec4)(z:ℂ)(n:ℕ):
    sympPair (zChain p (fun w=>chiAction (p w)) z n)=physicalChi:=by
  induction n with
  | zero => simp [zChain,sympPair]
  | succ n ih =>
    rw [zChain]
    unfold sympPair at *
    rw [transpose_mul]
    calc
      _=(zTransfer p (fun w=>chiAction (p w)) (rising z n))ᵀ*
        ((zChain p (fun w=>chiAction (p w)) z n)ᵀ*physicalChi*zChain p (fun w=>chiAction (p w)) z n)*
        zTransfer p (fun w=>chiAction (p w)) (rising z n):=by noncomm_ring
      _=physicalChi:=by rw [ih];exact actual_symplectic_transfer _

theorem finite_seed_pair_limit {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(R:r=(fun w=>chiAction (p w)))
    (z:ℂ)(Z:High B.radius z):
    Tendsto (fun n:ℕ=>sympPair (S.full (rising z n))) atTop (𝓝 (sympPair (S.highQ z))) :=by
  have N:∀w,r w⬝ᵥp w=0:=by rw [R];exact fun w=>chiAction_null _
  have H:=high_finite_iterate_limit S B D E N z Z
  have A:=sympPair_continuous.continuousAt.tendsto.comp H
  apply A.congr
  intro n
  change sympPair (zChain (physicalPChart p) (physicalRChart r) z n*S.full (rising z n))=_
  have C:physicalRChart r=(fun w=>chiAction (physicalPChart p w)):=by
    rw [R]
    funext w
    exact (chiAction_physical_chart p w).symm
  rw [C]
  exact symplectic_conjugate _ _ (physical_chain_symplectic _ _ _)

#print axioms sympPair_diag
#print axioms physical_chain_symplectic
#print axioms finite_seed_pair_limit
end AdS5CFT4.Perturbative.QSC.MixedQ
