import AdS5CFT4.Gauge.MagneticLandauHilbert

/-! # The longitudinal chiral dispersion from the Pauli-Weyl Hamiltonian
D₊=∂ₓ+(Bx−k), D₋=∂ₓ−(Bx−k); in Landau gauge these are the original
off-diagonal first-order rows of σ·(−i∇−qA). Reverse the external field
and interchange upper/lower components (and reflect the Y-Fourier label).
The scalar oscillator has energy-squared B rather than a massless chiral
channel on the lowest Gaussian rows; Pauli spin cancels that B for Weyl. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticLandau
open Real Complex
local instance (d:Box):Fact (0<d.Y):=⟨d.y_pos⟩
theorem opposite_L2 (d:Box) (F:Field d) (s:solves d (-1) (coeff d F)) (g:glued d (coeff d F)):
    F=0:=by
  have a:=((@AddCircle.fourierBasis d.Y ⟨d.y_pos⟩).repr (F 0)).memℓp.summable (by norm_num)
  have e:=opposite_empty d s g (by simpa [normal,coeff,AddCircle.fourierBasis_repr] using a)
  apply coeff_injective d;rw [e];funext k x
  change 0=AddCircle.fourierCoeff ((0:Slice d)) k
  rw [←@AddCircle.fourierBasis_repr d.Y ⟨d.y_pos⟩];simp
def covRow (d:Box) (σ:ℝ) (k:ℤ) (f:ℝ→ℂ) (x:ℝ):=
  deriv f x+((σ*(d.B*x-K d k):ℝ):ℂ)*f x
def weylH (d:Box) (σ p:ℝ) (u v:Row) (k:ℤ) (x:ℝ): ℂ × ℂ :=
  ((p:ℂ)*u k x-Complex.I*covRow d (-σ) k (v k) x,
    -Complex.I*covRow d σ k (u k) x-(p:ℂ)*v k x)
theorem positive_channel (d:Box) (F:Field d) (a:F∈zeroModes d) (p:ℝ) (k:ℤ) (x:ℝ):
    weylH d 1 p (coeff d F) 0 k x=((p:ℂ)*coeff d F k x,0) ∧
    weylH d (-1) p 0 (coeff d F) k x=(0,-(p:ℂ)*coeff d F k x):=by
  have z:=((actual_kernel d F).mp a).1 k x
  have s:covRow d 1 k ((coeff d F) k) x=0:=by unfold covRow;rw [z.deriv];simp [drift];ring
  simp [weylH,s,show ∀σ:ℝ,covRow d σ k (0:ℝ→ℂ) x=0 by intro σ;simp [covRow],neg_mul]
def oscillator (d:Box) (k:ℤ) (f:ℝ→ℂ) (x:ℝ):=
  -deriv (deriv f) x+(((d.B*x-K d k)^2:ℝ):ℂ)*f x

theorem scalar_LLL_mass_sq (d:Box) (F:Field d) (h:F∈zeroModes d) (k:ℤ) (x:ℝ):
    oscillator d k (coeff d F k) x=(d.B:ℂ)*coeff d F k x:=by
  let f:=coeff d F k
  let V:=fun x:ℝ=>((d.B*x-K d k:ℝ):ℂ)
  have e (y:ℝ):HasDerivAt f (-V y*f y) y:=by simpa [drift,V,f] using ((actual_kernel d F).mp h).1 k y
  have D:deriv f=fun y=> -V y*f y:=funext (fun y=>(e y).deriv)
  have v:HasDerivAt V (d.B:ℂ) x:=by simpa [V] using (((hasDerivAt_id' x).const_mul d.B).sub_const (K d k)).ofReal_comp
  have h2:deriv (deriv f) x=(-(d.B:ℂ)*f x+(-V x)*(-V x*f x)):=by rw [D];exact (v.neg.mul (e x)).deriv
  change -deriv (deriv f) x+_*f x=(d.B:ℂ)*f x;rw [h2];unfold V;push_cast;ring
#print axioms opposite_L2
#print axioms positive_channel
#print axioms scalar_LLL_mass_sq
end AdS5CFT4.Gauge.MagneticLandau
