import AdS5CFT4.Moduli.D3ThermalGas
import AdS5CFT4.Moduli.RenyiRebuiltThermal
/-! Reconstruction of the independent zero-coupling hyperbolic
oscillator thermal trace. Propagating H³ Plancherel densities are
explicit physical inputs: scalar p²/(2π²), Maxwell each polarization
(p²+1)/(2π²), Weyl each polarization (p²+1/4)/(2π²). The Maxwell
edge/anomaly choice is separately stated and not inferred from them. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Filter Set MeasureTheory AdS5CFT4.Moduli.Black.Gas
open scoped Topology
def bose1(k p:ℝ):ℝ:=p/(exp (k*p)-1)
def fermi1(k p:ℝ):ℝ:=p/(exp (k*p)+1)
def mode1(k:ℝ)(n:ℕ)(p:ℝ):ℝ:=p*exp (-(((n:ℝ)+1)*k*p))
theorem mode1_integral {k:ℝ}(kp:0<k)(n:ℕ):
    (∫p in Ioi (0:ℝ),mode1 k n p)= (1/k^2)*(1/((n:ℝ)+1)^2):=by
  have e:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=((n:ℝ)+1)*k) (by norm_num) (by positivity)
  norm_num [Real.Gamma_nat_eq_factorial] at e
  unfold mode1;rw [e];field_simp <;>ring
theorem mode1_sum {k p:ℝ}(kp:0<k)(pp:0<p):HasSum (fun n:ℕ=>mode1 k n p) (bose1 k p):=by
  let q:=exp (-(k*p))
  have hq:0<q:=exp_pos _
  have hlt:q<1:=exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos kp pp))
  have hm:∀n:ℕ,p*q*q^n=mode1 k n p:=by
    intro n;unfold mode1 q;rw [←exp_natCast_mul,mul_assoc,←exp_add];congr 2;ring
  have e:=(hasSum_geometric_of_lt_one hq.le hlt).mul_left (p*q)
  simp_rw [hm] at e
  convert e using 1
  unfold bose1 q;rw [exp_neg]
  have h:1<exp (k*p):=one_lt_exp_iff.mpr (mul_pos kp pp)
  field_simp <;>ring
theorem bose1_integral {k:ℝ}(kp:0<k):
    (∫p in Ioi (0:ℝ),bose1 k p)=π^2/(6*k^2):=by
  have hsum:HasSum (fun n:ℕ=>1/((n:ℝ)+1)^2) (π^2/6):=by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have mi:∀n:ℕ,IntegrableOn (mode1 k n) (Ioi 0):=by
    intro n;apply Integrable.of_integral_ne_zero;rw [mode1_integral kp];positivity
  have ni(n:ℕ):(∫p in Ioi (0:ℝ),‖mode1 k n p‖)=(1/k^2)*(1/((n:ℝ)+1)^2):=by
    rw [←mode1_integral kp];apply setIntegral_congr_fun measurableSet_Ioi;intro p pp
    change ‖mode1 k n p‖=mode1 k n p
    rw [Real.norm_eq_abs,abs_of_nonneg];unfold mode1;positivity [pp.out]
  have he:=hasSum_integral_of_summable_integral_norm mi (by simpa only [ni] using (hsum.mul_left (1/k^2)).summable)
  have eq:(∫p in Ioi (0:ℝ),∑'n:ℕ,mode1 k n p)=∫p in Ioi (0:ℝ),bose1 k p:=
    setIntegral_congr_fun measurableSet_Ioi (fun p hp=>(mode1_sum kp hp).tsum_eq)
  rw [eq] at he;simp only [mode1_integral kp] at he
  rw [he.unique (hsum.mul_left (1/k^2))];ring
theorem bose1_L1 {k:ℝ}(kp:0<k):IntegrableOn (bose1 k) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero;rw [bose1_integral kp];positivity
theorem fermi1_split {k p:ℝ}(kp:0<k)(pp:0<p):fermi1 k p=bose1 k p-2*bose1 (2*k) p:=by
  have h:1<exp (k*p):=one_lt_exp_iff.mpr (mul_pos kp pp)
  have e:exp ((2*k)*p)=exp (k*p)^2:=by rw [sq,←exp_add];congr 1 <;>ring
  unfold fermi1 bose1;rw [e]
  generalize exp (k*p)=X at h ⊢
  rw [show X^2-1=(X-1)*(X+1) by ring];field_simp [show X-1≠0 by linarith,show X+1≠0 by linarith] <;>ring
theorem fermi1_integral {k:ℝ}(kp:0<k):(∫p in Ioi (0:ℝ),fermi1 k p)=π^2/(12*k^2):=by
  have p2:0<2*k:=by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun p hp=>fermi1_split kp hp),
    integral_sub (bose1_L1 kp) ((bose1_L1 p2).const_mul 2),integral_const_mul,bose1_integral kp,bose1_integral p2];ring
theorem fermi1_L1 {k:ℝ}(kp:0<k):IntegrableOn (fermi1 k) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero;rw [fermi1_integral kp];positivity
def hyperEnergy(k:ℝ):ℝ:=(∫p in Ioi (0:ℝ),8*bose k p+8*fermi k p+2*bose1 k p+2*fermi1 k p)/(2*π^2)
theorem measured_energy {k:ℝ}(kp:0<k):hyperEnergy k=π^2/(2*k^4)+1/(4*k^2):=by
  have a:IntegrableOn (fun p=>8*bose k p) (Ioi 0):=(bose_integrable kp).const_mul 8
  have b:IntegrableOn (fun p=>8*fermi k p) (Ioi 0):=(fermi_integrable kp).const_mul 8
  have c:IntegrableOn (fun p=>2*bose1 k p) (Ioi 0):=(bose1_L1 kp).const_mul 2
  have d:IntegrableOn (fun p=>2*fermi1 k p) (Ioi 0):=(fermi1_L1 kp).const_mul 2
  have ab:IntegrableOn (fun p=>8*bose k p+8*fermi k p) (Ioi 0):=a.add b
  have abc:IntegrableOn (fun p=>8*bose k p+8*fermi k p+2*bose1 k p) (Ioi 0):=ab.add c
  unfold hyperEnergy;rw [integral_add abc d,integral_add ab c,integral_add a b,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    bose_integral kp,fermi_integral kp,bose1_integral kp,fermi1_integral kp]
  field_simp [kp.ne',pi_ne_zero] <;>ring
def hyperLogZ(k:ℝ):ℝ:=π^2/(6*k^3)+1/(4*k)
theorem partition_jet {k:ℝ}(kp:0<k):HasDerivAt hyperLogZ (-hyperEnergy k) k:=by
  rw [measured_energy kp];unfold hyperLogZ
  have j:=((hasDerivAt_const k (π^2)).div ((hasDerivAt_pow 3 k).const_mul 6) (by dsimp;positivity)).add
    ((hasDerivAt_const k 1).div ((hasDerivAt_id k).const_mul 4) (by dsimp;positivity))
  apply j.congr_deriv;simp;field_simp [kp.ne'] <;>ring
def propagating(q:ℝ):ℝ:=(q+1)*(7*q^2+1)/(24*q^3)
def edgeRestored(q:ℝ):ℝ:=propagating q+1/3
theorem thermal_replicas {q:ℝ}(qp:0<q)(qn:q≠1):
    2*π*(hyperLogZ (2*π*q)-q*hyperLogZ (2*π))/(1-q)=propagating q:=by
  unfold hyperLogZ propagating;field_simp [pi_ne_zero,qp.ne',show 1-q≠0 by exact sub_ne_zero.mpr (Ne.symm qn)] <;>ring
theorem free_normalized:edgeRestored 1=1:=by norm_num [edgeRestored,propagating]
theorem free_derivative:HasDerivAt edgeRestored (-1/2) 1:=by
  have x:=hasDerivAt_id (1:ℝ)
  have j:=(((x.add_const 1).mul (((x.pow 2).const_mul 7).add_const 1)).div ((x.pow 3).const_mul 24) (by norm_num)).add_const (1/3)
  unfold edgeRestored propagating
  apply j.congr_deriv;norm_num
#print axioms measured_energy
#print axioms thermal_replicas
#print axioms free_derivative
end AdS5CFT4.Moduli.RenyiRebuilt
