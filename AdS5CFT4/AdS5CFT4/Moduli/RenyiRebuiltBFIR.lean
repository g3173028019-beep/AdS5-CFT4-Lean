import AdS5CFT4.Moduli.RenyiRebuiltBFRadial
import AdS5CFT4.Moduli.RenyiRebuiltNonlinear
/-! Exact finite-q throat metric before the near-extremal limit.
The AdS₂/H² BF criterion is a local indicial check, independent of
the finite-q negative trial function. The H³ eigenvalue is 1+k²,
not a nonnormalizable H³ constant. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Set Filter AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology
def eta(q:ℝ):ℝ:=H q^2-1/2
def throatR(q z:ℝ):ℝ:=sqrt (1/2+eta q*z)
theorem eta_pos {q:ℝ}(qp:0<q):0<eta q:=by unfold eta;linarith [nonextreme qp]
theorem eta_relation {q:ℝ}(qp:0<q):q*eta q=H q/2:=by unfold eta;linear_combination smooth_eq qp/2
theorem radial_param {q z:ℝ}(qp:0<q)(zz:1<z):
    HasDerivAt (throatR q) (eta q/(2*throatR q z)) z:=by
  have p:0<1/2+eta q*z:=by positivity [eta_pos qp,show 0<z by linarith]
  unfold throatR
  apply (((hasDerivAt_id z).const_mul (eta q)).const_add (1/2)).sqrt p.ne' |>.congr_deriv
  simp [id_eq]
theorem throat_factor {q z:ℝ}(qp:0<q)(zz:1<z):
    f (mass (H q)) (throatR q z)=eta q^2*(z^2-1)/(throatR q z)^2:=by
  have Z:0<z:=by linarith
  have p:0<1/2+eta q*z:=by positivity [eta_pos qp]
  have s:(throatR q z)^2=1/2+eta q*z:=sq_sqrt p.le
  unfold f mass;rw [s]
  field_simp [p.ne']
  have n:1+H q^2*z*2-z≠0:=by
    have t:1+H q^2*z*2-z=2*(1/2+eta q*z):=by unfold eta;ring
    rw [t];positivity
  unfold eta;ring_nf <;>field_simp [n] <;>ring
theorem finite_pullback {q z:ℝ}(qp:0<q)(zz:1<z):
    q^2*f (mass (H q)) (throatR q z)=H q^2*(z^2-1)/(4*(throatR q z)^2) ∧
    (deriv (throatR q) z)^2/f (mass (H q)) (throatR q z)=1/(4*(z^2-1)):=by
  have ep:=eta_pos qp
  have zp:0<z:=by linarith
  have p:0<throatR q z:=by unfold throatR;positivity
  have Z:0<z^2-1:=by nlinarith
  have e:=eta_relation qp
  rw [throat_factor qp zz,(radial_param qp zz).deriv]
  constructor
  · field_simp [p.ne'];nlinarith only [congrArg (fun t:ℝ=>t^2) e]
  · field_simp [ep.ne',p.ne',Z.ne'] <;>ring
theorem throatR_limit(z:ℝ):Tendsto (fun q=>throatR q z) atTop (𝓝 (sqrt (1/2))) :=by
  have h:=lowT_radius.pow 2
  have s: (1/sqrt (2:ℝ))^2=1/2:=by rw [div_pow,sq_sqrt (by norm_num)];norm_num
  rw [s] at h
  have e:=(((h.sub_const (1/2)).mul_const z).const_add (1/2)).sqrt
  simpa [throatR,eta] using e
theorem true_product {z:ℝ}(zz:1<z):
    Tendsto (fun q=>q^2*f (mass (H q)) (throatR q z)) atTop (𝓝 ((z^2-1)/4)) ∧
    (∀q>0,(deriv (throatR q) z)^2/f (mass (H q)) (throatR q z)=1/(4*(z^2-1))) ∧
    Tendsto (fun q=>(throatR q z)^2) atTop (𝓝 (1/2)):=by
  have t:=(throatR_limit z).pow 2
  rw [sq_sqrt (by norm_num :0≤(1/2:ℝ))] at t
  have h:=lowT_radius.pow 2
  rw [div_pow,sq_sqrt (by norm_num :0≤(2:ℝ))] at h
  norm_num at h
  have j:=((h.mul_const (z^2-1)).div (t.const_mul 4) (by norm_num))
  refine ⟨?_,fun q qp=>(finite_pullback qp zz).2,t⟩
  have j':Tendsto (fun q=>H q^2*(z^2-1)/(4*(throatR q z)^2)) atTop (𝓝 ((z^2-1)/4)):=by convert j using 2 <;>ring
  apply j'.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with q qp;exact (finite_pullback qp zz).1.symm
theorem indicial_window(Δ k:ℝ):
    (Δ*(Δ-4)+2*(1+k^2))/4 < -1/4 ↔ (Δ-2)^2+2*k^2<1:=by constructor <;>intro H <;>nlinarith only [H]
#print axioms true_product
#print axioms indicial_window
end AdS5CFT4.Moduli.RenyiRebuilt
