import AdS5CFT4.Gauge.STUGaugedPlasmaEnergy
import AdS5CFT4.Gauge.STUCyclotronPhysical
/-! The true physical projected principal conductivity of two
gauged independent Cartan fields in an arbitrary STU state.
The third source is held flat; its medium charge and its influence
on the actual regular matrix are retained. This deformed boundary
theory includes an immobile equilibrium neutralizing background.
The leading weak-photon-coupling homogeneous hydrodynamic response
is not claimed a full bulk mixed-boundary spectral theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGaugedPlasma
open Real Complex Finset
open AdS5CFT4.Moduli.STU
open scoped BigOperators
def embed(x:R2):STUCyclotron.RVec:=![x 0,x 1,0]
def sigma(Q:Charge)(G h:ℝ):Sigma:=fun i j=>STUCyclotron.sigma Q G h i.castSucc j.castSucc
def density(Q:Charge)(G h:ℝ):R2:=fun i=>STUCyclotron.density Q G h i.castSucc
def w:=STUCyclotron.w

theorem actual_projected_form(Q:Charge)(G h:ℝ)(x:R2):
    realForm (sigma Q G h) x=STUIncoherent.absorption Q G h (embed x):=by
  rw [←STUCyclotron.actual_real_work]
  unfold realForm sigma STUCyclotron.realWork embed
  norm_num [Fin.sum_univ_two,Fin.sum_univ_three]

theorem actual_projected_pos {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (T:0<Temp Q 1 h)(x:R2)(X:x≠0):0<realForm (sigma Q G h) x:=by
  rw [actual_projected_form]
  apply STUIncoherent.absorption_positive gp hp qp T
  intro E
  apply X
  ext i;fin_cases i
  · exact congrFun E 0
  · exact congrFun E 1

theorem actual_gauged_charge_nonzero {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (H:0<Q 0∨0<Q 1):density Q G h≠0:=by
  intro z
  have p:∀i:Fin 3,0<Q i→0<STUCyclotron.density Q G h i:=by
    intro i I
    unfold STUCyclotron.density
    rw [STUIncoherent.boundary_charge gp hp qp]
    positivity [horizonM_pos hp qp]
  rcases H with H|H
  · have Z:=congrFun z 0
    change STUCyclotron.density Q G h 0=0 at Z
    exact ne_of_gt (p 0 H) Z
  · have Z:=congrFun z 1
    change STUCyclotron.density Q G h 1=0 at Z
    exact ne_of_gt (p 1 H) Z

theorem physical_two_photon_damping {Q:Charge}{G h e:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (T:0<Temp Q 1 h)(ep:0<e)(H:0<Q 0∨0<Q 1)(ell:ℂ)
    (root:polynomial (sigma Q G h) (density Q G h) (w Q G h) e ell=0):
    ((e:ℂ)*ell).re<0:=by
  have D:=true_plasma_strict_damping (sigma Q G h) (density Q G h) (w Q G h) e ell
    (STUCyclotron.physical_w_positive gp hp qp) ep (actual_gauged_charge_nonzero gp hp qp H)
    (actual_projected_pos gp hp qp T) root
  norm_num [Complex.mul_re]
  exact mul_neg_of_pos_of_neg ep D

theorem n_pos(n:R2)(np:n≠0):0<nSq n:=by
  unfold nSq
  by_contra! H
  have h0:n 0=0:=by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
  have h1:n 1=0:=by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
  apply np
  funext i;fin_cases i <;>assumption

theorem n_and_perp_positive(S:Sigma)(n:R2)(np:n≠0)(pos:∀x:R2,x≠0→0<realForm S x):
    0<nForm S n∧0<perpForm S n:=by
  have N:=pos n np
  have M:realForm S n=nForm S n:=by norm_num [realForm,nForm,Fin.sum_univ_two];ring
  have J:(![-n 1,n 0]:R2)≠0:=by
    intro E;apply np
    have a:=congrFun E 0;have b:=congrFun E 1
    norm_num at a b
    ext i;fin_cases i <;>assumption
  have H:=pos ![-n 1,n 0] J
  have F:realForm S ![-n 1,n 0]=perpForm S n:=by
    norm_num [realForm,perpForm,Fin.sum_univ_two];ring
  exact ⟨M ▸ N,F ▸ H⟩

#print axioms physical_two_photon_damping
#print axioms n_and_perp_positive
end AdS5CFT4.Gauge.STUGaugedPlasma
