import AdS5CFT4.Protected.AlignedBPSParticleMass
import AdS5CFT4.Protected.GlobalCoOrbitGravityBinding
noncomputable section
namespace AdS5CFT4.Protected.AlignedBPSParticle
open Real Filter Set
open scoped Topology
open AdS5CFT4.Protected.GlobalCoOrbit (probe orbit_zero actual_jet)
def coul(r:ℝ):ℝ:=1/r^2
lemma coul_jet{r:ℝ}(hr:0<r):HasDerivAt coul (-2/r^3) r:=by
 convert ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')) using 1
 · funext x;simp only [coul,one_div,Pi.inv_apply]
 · field_simp [hr.ne'] <;>ring
def scFlux(r:ℝ):ℝ:=r^3*(1+r^2)*deriv coul r
def emFlux(r:ℝ):ℝ:=r^3*deriv coul r
lemma scFlux_read{r:ℝ}(hr:0<r):scFlux r= -2*(1+r^2):=by unfold scFlux;rw [(coul_jet hr).deriv];field_simp [hr.ne'] <;>ring
lemma emFlux_read{r:ℝ}(hr:0<r):emFlux r= -2:=by unfold emFlux;rw [(coul_jet hr).deriv];field_simp [hr.ne'] <;>ring
/-- Actual global radial BF scalar equation and massless Maxwell equation. -/
theorem static_KG{r:ℝ}(hr:0<r):deriv scFlux r/r^3+4*coul r=0:=by
 have D:HasDerivAt scFlux (-4*r) r:=by
  apply (show HasDerivAt (fun x:ℝ=> -2*(1+x^2)) (-4*r) r by convert ((hasDerivAt_pow 2 r).const_add 1).const_mul (-2) using 1 <;>ring).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with s hs using scFlux_read hs
 rw [D.deriv];unfold coul;field_simp [hr.ne'] <;>ring
theorem static_Maxwell{r:ℝ}(hr:0<r):deriv emFlux r=0:=by
 apply ((hasDerivAt_const r (-2:ℝ)).congr_of_eventuallyEq ?_).deriv
 filter_upwards [lt_mem_nhds hr] with s hs using emFlux_read hs
def scalarProfile(κ m r:ℝ):ℝ:=(-sourceCharge κ m/(4*π^2))*coul r
def electricProfile(κ q r:ℝ):ℝ:=((2*κ^2)*q/(4*π^2))*coul r
theorem scalar_central_flux(κ m:ℝ):Tendsto (fun r=>2*π^2*r^3*(1+r^2)*deriv (scalarProfile κ m) r) (𝓝[>] (0:ℝ)) (𝓝 (sourceCharge κ m)):=by
 have C:Continuous (fun r:ℝ=>sourceCharge κ m*(1+r^2)):=by fun_prop
 have T:Tendsto (fun r:ℝ=>sourceCharge κ m*(1+r^2)) (𝓝[>] (0:ℝ)) (𝓝 (sourceCharge κ m)):=by simpa using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 apply T.congr';filter_upwards [self_mem_nhdsWithin] with r hr
 have h:0<r:=hr
 have D:=((coul_jet h).const_mul (-sourceCharge κ m/(4*π^2))).deriv
 change deriv (scalarProfile κ m) r=_ at D
 rw [D];field_simp [Real.pi_ne_zero,h.ne'] <;>ring
theorem electric_flux{κ:ℝ}(hk:0<κ)(q:ℝ){r:ℝ}(hr:0<r): -(1/(2*κ^2))*(2*π^2*r^3*deriv (electricProfile κ q) r)=q:=by
 have D:=((coul_jet hr).const_mul ((2*κ^2)*q/(4*π^2))).deriv
 change deriv (electricProfile κ q) r=_ at D
 rw [D];field_simp [Real.pi_ne_zero,hr.ne',hk.ne'] <;>ring
lemma BF_no_log(κ m:ℝ){r:ℝ}(hr:0<r):r^2*scalarProfile κ m r= -sourceCharge κ m/(4*π^2):=by unfold scalarProfile coul;field_simp [hr.ne'] <;>ring
theorem mass_jet{m q:ℝ}(hm:0<m)(hq:0<q):HasDerivAt (fun M=>probe 0 M q (m*q)) 1 m:=by
 have D:HasDerivAt (fun M:ℝ=>(1+q-0/q)*(M^2+(m*q)^2/q)) ((1+q-0/q)*(2*m)) m:=by
   convert (((hasDerivAt_pow 2 m).add_const ((m*q)^2/q)).const_mul (1+q-0/q)) using 1 <;>norm_num
 have Y:0<(1+q-0/q)*(m^2+(m*q)^2/q):=by simp;positivity
 have F:=D.sqrt Y.ne'
 convert F using 1
 · rfl
 · change 1=(1+q-0/q)*(2*m)/(2*probe 0 m q (m*q))
   rw [orbit_zero hm hq];field_simp [hm.ne',show 1+q≠0 by positivity] <;>ring
def scEnergy(κ m n r:ℝ):ℝ:=sourceCharge κ n*scalarProfile κ m r
def vecEnergy(κ q s r:ℝ):ℝ:=s*electricProfile κ q r
def gravEnergy(κ m n r:ℝ):ℝ:= (κ^2*m/(3*π^2))*deriv (fun μ=>probe μ n (r^2) (n*r^2)) 0
theorem actual_vector_energy(κ m q s r:ℝ):deriv (fun ε=>probe 0 m (r^2) (m*r^2)+ε*vecEnergy κ q s r) 0=vecEnergy κ q s r:=by
 simpa [add_comm] using (((hasDerivAt_id' (0:ℝ)).mul_const (vecEnergy κ q s r)).const_add (probe 0 m (r^2) (m*r^2))).deriv
/-- Original unit normalizations κ5²=4π²/N², g5²=2κ5²;
selected linearized fields only; central source mass μ=κ5² m/(3π²). -/
theorem measured_bulk_terms(κ m q s:ℝ){n r:ℝ}(hn:0<n)(hr:0<r):
 scEnergy κ m n r= -κ^2*m*n/(3*π^2*r^2)∧vecEnergy κ q s r=κ^2*q*s/(2*π^2*r^2)∧gravEnergy κ m n r= -κ^2*m*n/(6*π^2*r^2):=by
 constructor
 · unfold scEnergy scalarProfile
   have H:sourceCharge κ n*sourceCharge κ m=4*κ^2*m*n/3:=by unfold sourceCharge;rw [show (2*κ*n/sqrt 3)*(2*κ*m/sqrt 3)=(2*κ*n*(2*κ*m))/(sqrt 3)^2 by ring,Real.sq_sqrt (by norm_num:0≤(3:ℝ))];ring
   rw [show sourceCharge κ n*(-sourceCharge κ m/(4*π^2)*coul r)= -(sourceCharge κ n*sourceCharge κ m)/(4*π^2)*coul r by ring,H]
   unfold coul;field_simp [hr.ne',Real.pi_ne_zero] <;>ring
 constructor
 · unfold vecEnergy electricProfile coul;field_simp [hr.ne',Real.pi_ne_zero] <;>ring
 · unfold gravEnergy;rw [(actual_jet hn (sq_pos_of_ne_zero hr.ne')).deriv];field_simp [hr.ne',Real.pi_ne_zero] <;>ring
theorem true_no_force(κ m:ℝ){n r:ℝ}(hn:0<n)(hr:0<r):scEnergy κ m n r+vecEnergy κ m n r+gravEnergy κ m n r=0:=by
 obtain ⟨S,V,G⟩:=measured_bulk_terms κ m m n hn hr
 rw [S,V,G];field_simp [hr.ne',Real.pi_ne_zero] <;>ring
#print axioms static_KG
#print axioms static_Maxwell
#print axioms scalar_central_flux
#print axioms electric_flux
#print axioms mass_jet
#print axioms measured_bulk_terms
#print axioms true_no_force
end AdS5CFT4.Protected.AlignedBPSParticle
