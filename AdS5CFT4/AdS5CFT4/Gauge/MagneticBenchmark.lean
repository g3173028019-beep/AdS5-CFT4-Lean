import AdS5CFT4.Gauge.MagneticWeyl
import AdS5CFT4.Gauge.MagneticRWeights
import AdS5CFT4.Gauge.MagneticFermi
import AdS5CFT4.Gauge.MagneticThermodynamics
import AdS5CFT4.Gauge.AnomalyLedger
/-! # Magnetic IR benchmark: the independently counted free chiral gas versus BTZ
Weak rows use the equal-Cartan unit in the four-dimensional chiral spinor
and geometric torus flux quantization. The left/right labels below are for
positive field polarity, and are exchanged under B↦−B. At leading planar
order the strong/free ratio is 2/√3 rather than one: this thermal quantity
is not protected. No finite-coupling interpolation or a finite-N gravity
loop correction is being inserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticLandau
open Real AdS5CFT4.Moduli AdS5CFT4.Gauge.MagneticBTZ
def triple (d:Box):Box where
  n:=3*d.n+2
  X:=d.X
  Y:=d.Y
  B:=3*d.B
  x_pos:=d.x_pos
  y_pos:=d.y_pos
  b_pos:=mul_pos (by norm_num) d.b_pos
  quantized:=by push_cast;linear_combination 3*d.quantized
/-- One degree-3M chiral space and the three independent degree-M spaces
of the opposite velocity. Each factor on the RHS is the space of actual
Fourier-realized sections, rather than a nominal count of labels. -/
def right (d:Box):=Module.finrank ℂ (zeroModes (triple d))
def left (d:Box):=Module.finrank ℂ (Fin 3 → zeroModes d)
def weakEntropyT (d:Box) (colors:ℕ) (T:ℝ):=
  (colors:ℝ)*((right d:ℝ)+(left d:ℝ))*MagneticGas.entropyT T/(d.X*d.Y)
theorem chirality (d:Box):right d=3*M d ∧ left d=3*M d:=by
  constructor
  · unfold right;rw [rank_zeroModes];simp [triple,M];omega
  · letI : Module.Finite ℂ (zeroModes d):=Module.Finite.equiv (LinearEquiv.ofInjective (embed d) (realize_injective d))
    unfold left;rw [Module.finrank_pi_fintype];simp [rank_zeroModes,Nat.mul_comm]
theorem weak_dictionary (d:Box) (B:ℝ) (cal:d.B=qUnit*abs B) (colors:ℕ) {T:ℝ} (p:0<T):
    (colors:ℝ)*(left d)/(d.X*d.Y)=sqrt 3*colors*abs B/(4*π) ∧
    weakEntropyT d colors T=sqrt 3*colors*abs B/12:=by
  have sq:(sqrt (3:ℝ))^2=3:=sq_sqrt (by norm_num)
  have ps:0<sqrt (3:ℝ):=by positivity
  have e:qUnit*abs B*(d.X*d.Y)=2*π*(M d:ℝ):=by rw [←cal,←mul_assoc];simpa [M] using d.quantized
  unfold qUnit qScalar at e;field_simp [ps.ne'] at e
  obtain ⟨r,l⟩:=chirality d
  constructor
  · rw [l];push_cast;field_simp [pi_ne_zero,d.x_pos.ne',d.y_pos.ne']
    linear_combination (norm:=ring_nf) -((sqrt 3)*(colors:ℝ))*e + (4*π*(M d:ℝ)*(colors:ℝ))*sq <;> rw [sq] <;>ring
  · unfold weakEntropyT;rw [(MagneticGas.thermal_channel p).2,r,l];push_cast
    field_simp [d.x_pos.ne',d.y_pos.ne']
    linear_combination (norm:=ring_nf) (-6*(sqrt 3)*(colors:ℝ))*e + (24*π*(M d:ℝ)*(colors:ℝ))*sq <;> rw [sq] <;>ring

theorem finite_SYM (d:Box) (B:ℝ) (cal:d.B=qUnit*abs B) (N:ℕ) (n:0<N) {T:ℝ} (p:0<T):
    weakEntropyT d (Anomaly.adjointDim N) T=sqrt 3*((N:ℝ)^2-1)*abs B/12:=by
  have a:(Anomaly.adjointDim N:ℝ)+1=(N:ℝ)^2:=by exact_mod_cast Anomaly.actual_adjoint_rank N n
  rw [(weak_dictionary d B cal _ p).2,show (Anomaly.adjointDim N:ℝ)=(N:ℝ)^2-1 by linarith]

theorem two_endpoints (d:Box) {gs α L G10 G5 r ℓ H W G3 B T:ℝ}
    (cal:d.B=qUnit*abs B) (hT:0<T) (hg:0<gs) (hα:0<α) (hL:0<L)
    (h10:0<G10) (h5:0<G5) (hr:0<r) (N:ℕ)
    (q:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4) (s5:EHZeroModeMatches L G10 G5)
    (p:0<ℓ) (h:0<H) (w:0<W) (g:0<G3) (full:ecc L ℓ H W H (L*B))
    (red:single W d.X d.Y G5 G3):
    entropy ℓ H W G5/temp ℓ H=(2/sqrt 3)*weakEntropyT d (N^2) T:=by
  rw [(D3_central_per_area hg hα hL h10 h5 hr N q iib s5 p h w d.x_pos d.y_pos g full red).2,(weak_dictionary d B cal _ hT).2]
  push_cast;field_simp [show sqrt (3:ℝ)≠0 by positivity] <;> ring
#print axioms chirality
#print axioms finite_SYM
#print axioms two_endpoints
end AdS5CFT4.Gauge.MagneticLandau
