import AdS5CFT4.Gauge.R4TauUV
import AdS5CFT4.Gauge.R4TauUVRegular
import AdS5CFT4.Gauge.R4TauBoundaryHigher
import AdS5CFT4.Gauge.R4KappaPhysical
/-! Selected O(α′³) homogeneous ω² Kubo readout with absolute
normalization in the physical fixed-T scheme, from the actually
derived radial log flux. The supplied higher-derivative
order-reduced tensor Eq3.21, Minkowski prescription and local
counterterm prescription remain physical inputs. No all-ω solution
or full ten-dimensional eight-derivative completion is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Tau
open Real Filter
open AdS5CFT4.Gauge.R4Chaos (radiusAtT fixed_radius_jet)
open AdS5CFT4.Gauge.R4Kappa (curvatureK actual_kappa_jet)
open scoped Topology
/-- True readout: overall n H⁴/(4π²); w=ω/(2H).
The checked finite coefficient at fixed H is 1-log2 and
its γ derivative is 995/2−165log2. -/
def omegaCoeff(T γ n:ℝ):ℝ:=
  n*(radiusAtT T γ)^2/(16*π^2)*(1-log 2+γ*(995/2-165*log 2))
def eta(T γ n:ℝ):ℝ:=
  n*(radiusAtT T γ)^3/(8*π^2)*(1+γ*180)
theorem actual_omega_coeff_jet {T:ℝ}(ht:0<T)(n:ℝ):
    omegaCoeff T 0 n=n*T^2/16*(1-log 2) ∧
    HasDerivAt (fun γ=>omegaCoeff T γ n) (n*T^2/16*(935/2-135*log 2)) 0:=by
  have R:=fixed_radius_jet T
  constructor
  · unfold omegaCoeff;rw [R.1];norm_num;field_simp [pi_ne_zero] <;>ring <;>simp
  · have A:=((R.2.pow 2).const_mul n).div_const (16*π^2)
    have B:=((hasDerivAt_id' (0:ℝ)).mul_const (995/2-165*log 2)).const_add (1-log 2)
    apply (A.fun_mul B).congr_deriv
    simp only [Pi.pow_apply,R.1]
    norm_num
    field_simp [pi_ne_zero] <;>ring <;>simp
theorem actual_eta_jet {T:ℝ}(ht:0<T)(n:ℝ):
    eta T 0 n=π*n*T^3/8 ∧ HasDerivAt (fun γ=>eta T γ n) (135*(π*n*T^3/8)) 0:=by
  have R:=fixed_radius_jet T
  constructor
  · unfold eta;rw [R.1];norm_num;field_simp [pi_ne_zero] <;>ring <;>simp
  · have A:=((R.2.pow 3).const_mul n).div_const (8*π^2)
    have B:=((hasDerivAt_id' (0:ℝ)).mul_const 180).const_add 1
    unfold eta
    apply (A.fun_mul B).congr_deriv
    simp only [Pi.pow_apply,R.1]
    norm_num
    field_simp [pi_ne_zero] <;>ring <;>simp
def tau(T γ n:ℝ):ℝ:=(omegaCoeff T γ n+curvatureK T γ n/2)/eta T γ n
theorem actual_relaxation_jet {T n:ℝ}(ht:0<T)(hn:0<n):
    tau T 0 n=(2-log 2)/(2*π*T)∧
    HasDerivAt (fun γ=>tau T γ n) (375/(4*π*T)) 0:=by
  have E:=actual_eta_jet ht n
  have W:=actual_omega_coeff_jet ht n
  have K:=actual_kappa_jet ht n
  have P:0<eta T 0 n:=by rw [E.1];positivity
  constructor
  · rw [tau,E.1,W.1,K.1]
    field_simp [ht.ne',hn.ne',pi_ne_zero];ring
  · apply ((W.2.add (K.2.div_const 2)).div E.2 P.ne').congr_deriv
    simp only [Pi.add_apply]
    rw [E.1,W.1,K.1]
    field_simp [ht.ne',hn.ne',pi_ne_zero];ring
#print axioms actual_omega_coeff_jet
#print axioms actual_eta_jet
#print axioms actual_relaxation_jet
end AdS5CFT4.Gauge.R4Tau
