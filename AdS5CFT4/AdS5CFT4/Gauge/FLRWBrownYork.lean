import AdS5CFT4.Gauge.FLRWCutoffGeometry
import AdS5CFT4.Gauge.FLRWRicci
/-! The original finite-z Brown--York tensor plus the standard AdS5
volume and intrinsic Einstein counterterms on actual homogeneous
FLRW slices. Outward-normal sign convention T^i_j =
(K δ^i_j−K^i_j−3δ^i_j/L+L G^i_j[γ]/2)/(8πG5).
In the minimal conformally-flat scheme, log CT variation vanishes
(up to separate finite R² schemes). Proper time on the cutoff
is dτ=n_cut dt; actual proper speed/acceleration previously checked.
No Friedmann equation for the prescribed boundary geometry. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real Filter
open scoped Topology

def cutoffEinstein(L a v w z:ℝ)(i:Ix4):ℝ:=
  mixedEinstein (cutScale L a v z) v (w/cutLapse L a v w z) i

theorem actual_cutoff_Gtime(L a v w z:ℝ):
    cutoffEinstein L a v w z 0= -3*(v/cutScale L a v z)^2:=by
  unfold cutoffEinstein;rw [actual_Einstein_time]

theorem actual_cutoff_Gspace(L a v w z:ℝ)(i:Ix4)(hi:i≠0):
    cutoffEinstein L a v w z i= -2*(w/cutLapse L a v w z)/cutScale L a v z-
      (v/cutScale L a v z)^2:=by
  unfold cutoffEinstein;rw [actual_Einstein_space _ _ _ i hi]

def BYtime(L G a v w z:ℝ):ℝ:=
  (3*mixedK (cutScale L a v) L z-3/L+(L/2)*cutoffEinstein L a v w z 0)/(8*π*G)
def BYspace(L G a v w z:ℝ):ℝ:=
  (mixedK (cutLapse L a v w) L z+2*mixedK (cutScale L a v) L z-3/L+
    (L/2)*cutoffEinstein L a v w z 1)/(8*π*G)

def cutEnergy(L G a v w z:ℝ):ℝ:= -(L/z)^4*BYtime L G a v w z
def cutPressure(L G a v w z:ℝ):ℝ:=(L/z)^4*BYspace L G a v w z

theorem actual_cut_energy {L G a v w z:ℝ}(ln:L≠0)(gn:G≠0)(an:a≠0)(zn:z≠0)(sn:scale a v z≠0):
    cutEnergy L G a v w z=3*L^3*v^4/(64*π*G*a^2*(scale a v z)^2):=by
  unfold cutEnergy BYtime
  rw [actual_Kspace ln zn sn,actual_cutoff_Gtime]
  unfold cutScale
  field_simp [ln,gn,zn,sn,an,pi_ne_zero]
  simp only [scale,c]
  field_simp [an]
  ring

def pressureNumerator(a v w z:ℝ):ℝ:=
  -6*d a v w*a*c a v-4*(c a v)^2+w*c a v+6*d a v w*(c a v)^2*z^2

theorem actual_cut_pressure {L G a v w z:ℝ}(ln:L≠0)(gn:G≠0)(an:a≠0)(zn:z≠0)
    (sn:scale a v z≠0)(nn:lapse a v w z≠0):
    cutPressure L G a v w z=
      L^3/(8*π*G)*pressureNumerator a v w z/(lapse a v w z*(scale a v z)^2):=by
  unfold cutPressure BYspace
  rw [actual_Ktime ln zn nn,actual_Kspace ln zn sn,actual_cutoff_Gspace _ _ _ _ _ 1 (by decide)]
  unfold cutLapse cutScale pressureNumerator
  field_simp [ln,gn,zn,sn,nn,an,pi_ne_zero]
  rw [lapse_formula]
  unfold scale c d
  field_simp [an]
  ring

def energy(L G a v:ℝ):ℝ:=3*L^3*v^4/(64*π*G*a^4)
def pressure(L G a v w:ℝ):ℝ:=L^3*(v^4-4*a*w*v^2)/(64*π*G*a^4)

theorem cutoff_energy_UV {L G a:ℝ}(ln:L≠0)(gn:G≠0)(an:a≠0)(v w:ℝ):
    Tendsto (cutEnergy L G a v w) (𝓝[≠] 0) (𝓝 (energy L G a v)):=by
  let f:ℝ→ℝ:=fun z=>3*L^3*v^4/(64*π*G*a^2*(scale a v z)^2)
  have H:ContinuousAt f 0:=by
    unfold f scale c
    fun_prop (disch:=simp [an,gn,pi_ne_zero])
  have S:∀ᶠ z:ℝ in 𝓝 0,scale a v z≠0:=by
    have D:ContinuousAt (scale a v) 0:=by unfold scale;fun_prop
    exact D.eventually_ne (by simp [scale,an])
  have F:f 0=energy L G a v:=by unfold f energy scale;simp;ring
  have T:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  rw [F] at T
  apply T.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds S,self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with z sz zz
  exact (actual_cut_energy ln gn an zz sz).symm

theorem cutoff_pressure_UV {L G a:ℝ}(ln:L≠0)(gn:G≠0)(an:a≠0)(v w:ℝ):
    Tendsto (cutPressure L G a v w) (𝓝[≠] 0) (𝓝 (pressure L G a v w)):=by
  let f:ℝ→ℝ:=fun z=>L^3/(8*π*G)*pressureNumerator a v w z/(lapse a v w z*(scale a v z)^2)
  have H:ContinuousAt f 0:=by
    unfold f pressureNumerator lapse scale c d
    fun_prop (disch:=simp [an,gn,pi_ne_zero])
  have S:∀ᶠ z:ℝ in 𝓝 0,scale a v z≠0:=by
    have D:ContinuousAt (scale a v) 0:=by unfold scale;fun_prop
    exact D.eventually_ne (by simp [scale,an])
  have N:∀ᶠ z:ℝ in 𝓝 0,lapse a v w z≠0:=by
    have D:ContinuousAt (lapse a v w) 0:=by unfold lapse;fun_prop
    exact D.eventually_ne (by simp [lapse])
  have F:f 0=pressure L G a v w:=by
    unfold f pressure pressureNumerator scale lapse c d
    simp [an,gn]
    field_simp [an,gn,pi_ne_zero]
    ring
  have T:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  rw [F] at T
  apply T.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds S,mem_nhdsWithin_of_mem_nhds N,
    self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with z sz nz zz
  exact (actual_cut_pressure ln gn an zz sz nz).symm

#print axioms actual_cut_energy
#print axioms actual_cut_pressure
#print axioms cutoff_energy_UV
#print axioms cutoff_pressure_UV
end AdS5CFT4.Gauge.FLRW
