import AdS5CFT4.Moduli.STUBYCutoff
import AdS5CFT4.Moduli.D3ChargedSolution
/-! Equal three-Cartan STU solution is the actual canonically
normalized diagonal RN5 background. With u²=r²+q and
a=√(3Mq)/L, the original STU metric and each actual source
reduce to RN, A_i=phi/√3, so a charge-two SO(2) scalar has
diagonal charge 2/√3 in the A_R=A/L convention. Explicit equal
extremal parameters q=2h², M=27h⁴ give a nonempty genuine
positive-radius family. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Set
open AdS5CFT4.Moduli.STU
def equalQ (q:ℝ):AdS5CFT4.Moduli.STU.Charge:=fun _=>q
def rnRadius (q r:ℝ):ℝ:=sqrt (r^2+q)
def rnA (L M q:ℝ):ℝ:=sqrt (3*M*q)/L
theorem radius_pos {q r:ℝ} (hq:0≤q) (rp:0<r):0<rnRadius q r:=by unfold rnRadius;positivity
theorem radius_sq {q r:ℝ} (hq:0≤q):rnRadius q r^2=r^2+q:=sq_sqrt (by positivity)
theorem radius_jet {q r:ℝ} (hq:0≤q) (rp:0<r):HasDerivAt (rnRadius q) (r/rnRadius q r) r:=by
  unfold rnRadius
  apply (((hasDerivAt_pow 2 r).add_const q).sqrt (by positivity)).congr_deriv
  ring
theorem equal_root {q r:ℝ} (hq:0≤q) (rp:0<r):rootP (equalQ q) r=rnRadius q r:=by
  apply (pow_left_inj₀ (root_pos _ _).le (radius_pos hq rp).le (by decide:6≠0)).mp
  rw [root_six (Q:=equalQ q) rp (fun i=>hq)]
  unfold P B equalQ
  rw [show rnRadius q r^6=(rnRadius q r^2)^3 by ring,radius_sq hq]
  ring
theorem canonical_a_sq {L M q:ℝ} (lp:0<L) (M0:0≤M) (q0:0≤q):
    (rnA L M q)^2=3*M*q/L^2:=by
  unfold rnA
  rw [div_pow,sq_sqrt (by positivity)]
theorem equal_metric_factors {L M q r:ℝ} (lp:0<L) (rp:0<r) (q0:0≤q) (M0:0≤M):
    fEF (equalQ q) M L r=AdS5CFT4.Moduli.Charge.blackF L (M/L^2) (rnA L M q) (rnRadius q r) ∧
    cEF (equalQ q) r=r/rnRadius q r ∧ xEF (equalQ q) L r=(rnRadius q r)^2/L^2:=by
  have root:=equal_root q0 rp
  have up:=radius_pos q0 rp
  have u2:=radius_sq (r:=r) q0
  constructor
  · unfold fEF D P B equalQ AdS5CFT4.Moduli.Charge.blackF
    have H:rootP (fun _:Fin 3=>q) r=rnRadius q r:=root
    rw [H,canonical_a_sq lp M0 q0]
    field_simp [lp.ne',up.ne']
    rw [←u2]
    ring_nf
    rw [u2]
    ring
  · unfold cEF xEF
    rw [root]
    exact ⟨rfl,rfl⟩
theorem equal_X {q r:ℝ} (q0:0≤q) (rp:0<r) (i:Fin 3):
    exp (lX (equalQ q) i r)=1:=by
  rw [X_actual (Q:=equalQ q) rp (fun i=>q0),equal_root q0 rp,radius_sq q0]
  unfold B equalQ
  exact div_self (by positivity)
theorem equal_potential {L M q r h:ℝ} (lp:0<L) (rp:0<r) (hp:0<h) (q0:0≤q) (M0:0≤M) (i:Fin 3):
    A0 (equalQ q) M L h i r=
      AdS5CFT4.Moduli.Charge.phi (rnRadius q h) (rnA L M q) (rnRadius q r)/sqrt 3:=by
  unfold A0 w B equalQ AdS5CFT4.Moduli.Charge.phi rnA
  rw [radius_sq q0,radius_sq q0,show 3*M*q=3*(M*q) by ring,sqrt_mul (by norm_num:0≤(3:ℝ))]
  have nz:sqrt (3:ℝ)≠0:=by positivity
  field_simp [lp.ne',nz,show r^2+q≠0 by positivity,show h^2+q≠0 by positivity] <;> ring
theorem chosen_extremal {L h:ℝ} (lp:0<L) (hp:0<h):
    let q:=2*h^2
    let M:=27*h^4
    let H:=rnRadius q h
    let a:=rnA L M q
    a^2*L^2=6*H^6 ∧ AdS5CFT4.Moduli.Charge.horizonM L H a=M/L^2 ∧ D (equalQ q) M h=0:=by
  intro q M H a
  have q0:0≤q:=by unfold q;positivity
  have M0:0≤M:=by unfold M;positivity
  have H0:0<H:=radius_pos q0 hp
  have H2:H^2=h^2+q:=radius_sq q0
  have A2:a^2=3*M*q/L^2:=canonical_a_sq lp M0 q0
  constructor
  · rw [A2,show H^6=(H^2)^3 by ring,H2]
    unfold q M
    field_simp [lp.ne'] <;>ring
  · constructor
    · unfold AdS5CFT4.Moduli.Charge.horizonM
      rw [A2,show H^4=(H^2)^2 by ring,H2]
      field_simp [lp.ne',H0.ne',show h^2+q≠0 by positivity]
      unfold q M
      ring
    · unfold D P B equalQ q M
      ring
def diagonalCharge:ℝ:=2/sqrt 3
theorem diagonal_charge_sq:diagonalCharge^2=4/3:=by
  unfold diagonalCharge
  rw [div_pow,sq_sqrt (by norm_num:0≤(3:ℝ))]
  norm_num
theorem actual_R_source {L M q r h:ℝ} (lp:0<L) (rp:0<r) (hp:0<h) (q0:0≤q) (M0:0≤M) (i:Fin 3):
    2*(A0 (equalQ q) M L h i r/L)=diagonalCharge*
      (AdS5CFT4.Moduli.Charge.phi (rnRadius q h) (rnA L M q) (rnRadius q r)/L):=by
  rw [equal_potential lp rp hp q0 M0]
  unfold diagonalCharge
  ring
#print axioms equal_metric_factors
#print axioms equal_potential
#print axioms chosen_extremal
#print axioms actual_R_source
end AdS5CFT4.Gauge.RNScalar

