import AdS5CFT4.Gauge.VaidyaCurvature
/-! Actual trace-reversed Einstein source, physical stress, null-energy
condition iff nonnegative mass injection, and covariant conservation.
The radial flux is per physical Cartesian transverse coordinate volume;
the three-plane area weight is (r/L)^3. No distributional shell assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya
open Real Set Filter AdS5CFT4.Moduli.Black Ix
open scoped Topology
def pair (g:Ix→Ix→ℝ) (a b:Ix→ℝ):ℝ:=sum5 (fun i=>sum5 (fun j=>a i*g i j*b j))
def trace (gi T:Ix→Ix→ℝ):ℝ:=sum5 (fun i=>sum5 (fun j=>gi i j*T i j))
def raise (gi T:Ix→Ix→ℝ) (a b:Ix):ℝ:=sum5 (fun i=>gi a i*T i b)
def scalarR (L:ℝ) (m:ℝ→ℝ) (t r:ℝ):ℝ:=trace (dynamicInverse L m t r) (actualRicci L m t r)
theorem trace_source (L m r d:ℝ):trace (inverse L r (f L m r)) (nullSource L d r)=0:=by
  simp [trace,sum5,inverse,nullSource]
theorem actual_scalar_curvature {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (D:∀s:ℝ,HasDerivAt m (d s) s):
    scalarR L m t r= -20/L^2:=by
  have E(a b:Ix):actualRicci L m t r a b=nullSource L (d t) r a b-4/L^2*dynamicMetric L m t r a b:=
    eq_sub_of_add_eq (actual_Einstein_source hl hr D a b)
  unfold scalarR trace
  simp_rw [E]
  simp [sum5,dynamicInverse,dynamicMetric,inverse,metric,nullSource,ite_mul,mul_ite]
  field_simp [hl.ne',hr.ne'] <;>ring
def dust (L G d r:ℝ) (a b:Ix):ℝ:=nullSource L d r a b/(8*Real.pi*G)
theorem actual_cosmological_Einstein {L G r t:ℝ} (hl:0<L) (hg:0<G) (hr:0<r) {m d:ℝ→ℝ}
    (D:∀s:ℝ,HasDerivAt m (d s) s) (a b:Ix):
    actualRicci L m t r a b-(1/2)*scalarR L m t r*dynamicMetric L m t r a b-
      6/L^2*dynamicMetric L m t r a b=8*Real.pi*G*dust L G (d t) r a b:=by
  rw [actual_scalar_curvature hl hr D]
  unfold dust
  rw [show 8*Real.pi*G*(nullSource L (d t) r a b/(8*Real.pi*G))=nullSource L (d t) r a b by
    field_simp [hg.ne',Real.pi_ne_zero]]
  rw [←actual_Einstein_source hl hr D a b]
  ring
theorem dust_pair (L G d r:ℝ) (a b:Ix→ℝ):
    pair (dust L G d r) a b=3*d/(16*Real.pi*G*L^2*r^3)*a v*b v:=by
  simp [pair,dust,nullSource,sum5] <;>ring <;>simp
def outgoing (F:ℝ):Ix→ℝ | v=>1 | Ix.r=>F/2 | x _=>0
def incoming:Ix→ℝ | Ix.r=> -1 | _=>0
theorem actual_outgoing_null (L r F:ℝ):pair (metric L r F) (outgoing F) (outgoing F)=0:=by
  simp [pair,sum5,metric,outgoing];ring
theorem actual_incoming_null (L r F:ℝ):pair (metric L r F) incoming incoming=0:=by simp [pair,sum5,metric,incoming]
theorem null_energy_iff {L G r:ℝ} (hl:0<L) (hg:0<G) (hr:0<r) (d F:ℝ):
    (∀a:Ix→ℝ,pair (metric L r F) a a=0→0≤pair (dust L G d r) a a) ↔ 0≤d:=by
  constructor
  · intro H
    have E:=H (outgoing F) (actual_outgoing_null L r F)
    rw [dust_pair] at E
    norm_num [outgoing] at E
    have p:0<16*Real.pi*G*L^2*r^3:=by positivity [Real.pi_pos]
    have Q:0*(16*Real.pi*G*L^2*r^3)≤3*d:=(le_div_iff₀ p).mp E
    linarith
  · intro h a ha
    rw [dust_pair,show 3*d/(16*Real.pi*G*L^2*r^3)*a v*a v=(3*d/(16*Real.pi*G*L^2*r^3))*(a v)^2 by ring]
    positivity [Real.pi_pos]
def raisedDust (L G d r:ℝ) (a b:Ix):ℝ:=if a=Ix.r ∧ b=v then 3*d/(16*Real.pi*G*L^2*r^3) else 0
theorem actual_raised_dust (L G d r F:ℝ) (a b:Ix):
    raise (inverse L r F) (dust L G d r) a b=raisedDust L G d r a b:=by
  cases a <;>cases b <;>simp [raise,inverse,dust,nullSource,sum5,raisedDust] <;>ring
def dustDiv (L G:ℝ) (m d:ℝ→ℝ) (t r:ℝ) (b:Ix):ℝ:=
  sum5 (fun a=>coordD (fun s u=>raise (dynamicInverse L m s u) (dust L G (d s) u) a b) t r a+
    sum5 (fun k=>actualConnection L m t r a a k*raise (dynamicInverse L m t r) (dust L G (d t) r) k b-
      actualConnection L m t r k a b*raise (dynamicInverse L m t r) (dust L G (d t) r) a k))
theorem dust_covariantly_conserved {L G r t:ℝ} (hl:0<L) (hg:0<G) (hr:0<r) {m d:ℝ→ℝ}
    (D:HasDerivAt m (d t) t) (b:Ix):
    dustDiv L G m d t r b=0:=by
  have R:deriv (fun u:ℝ=>3*d t/(16*Real.pi*G*L^2*u^3)) r=
      -9*d t/(16*Real.pi*G*L^2*r^4):=by
    apply HasDerivAt.deriv
    apply ((hasDerivAt_const r (3*d t)).fun_div
      (((hasDerivAt_id' r).pow 3).const_mul (16*Real.pi*G*L^2))
      (show 16*Real.pi*G*L^2*r^3≠0 by positivity [Real.pi_pos])).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [hg.ne',hl.ne',hr.ne',Real.pi_ne_zero] <;>ring
  unfold dustDiv dynamicInverse
  simp_rw [actual_raised_dust,actual_connection hl hr D]
  cases b <;>simp [sum5,coordD,raisedDust,connection,coeff,R,ite_mul,mul_ite,ite_div]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [hl.ne',hg.ne',hr.ne',Real.pi_ne_zero] <;>ring
def energyDensity (L G m:ℝ):ℝ:=3*m/(16*Real.pi*G*L^5)
def incomingPower (L G d r:ℝ):ℝ:=(r/L)^3*raisedDust L G d r Ix.r v
theorem radial_power {L r:ℝ} (hl:0<L) (hr:0<r) (G d:ℝ):
    incomingPower L G d r=energyDensity L G d:=by
  unfold incomingPower raisedDust energyDensity
  simp only [ite_true,and_self]
  field_simp [hl.ne',hr.ne'] <;>ring
theorem energy_density_jet {L r:ℝ} (hl:0<L) (hr:0<r) (G:ℝ) {m:ℝ→ℝ} {t d:ℝ}
    (D:HasDerivAt m d t):HasDerivAt (fun s=>energyDensity L G (m s)) (incomingPower L G d r) t:=by
  rw [radial_power hl hr G d]
  exact (D.const_mul 3).div_const (16*Real.pi*G*L^5)
#print axioms actual_scalar_curvature
#print axioms actual_cosmological_Einstein
#print axioms null_energy_iff
#print axioms dust_covariantly_conserved
#print axioms energy_density_jet
end AdS5CFT4.Gauge.Vaidya
