import AdS5CFT4.Gauge.ColliderWeyl
/-! Actual parity-even four-dimensional free current collider,
not the stress-tensor collider. A complex scalar current has the
original one derivative difference. A left Weyl current has the
original Pauli spin bilinear without the extra stress derivative.
Detector aligned along third spatial axis; later express the result
in frame-invariant lengths and prove the genuine angular mean. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentCollider
open Complex
open AdS5CFT4.Gauge.Collider (S Spin bidi bidi_value spinCurrent spinCurrent_value)
open scoped BigOperators

abbrev Pol:=S→ℂ
def norm2 (ε:Pol):ℝ:=∑i:S,Complex.normSq (ε i)
def longitudinal (ε:Pol):ℝ:=Complex.normSq (ε 2)
def transverse (ε:Pol):ℝ:=Complex.normSq (ε 0)+Complex.normSq (ε 1)

theorem decomposition (ε:Pol):norm2 ε=transverse ε+longitudinal ε:=by
  simp [norm2,transverse,longitudinal,Fin.sum_univ_three]

/-- Original scalar current i(φ*∂φ−∂φ*φ) on the pair.
The two actual creation rays have opposite spatial momenta. -/
def scalarPair (ε:Pol) (e σ:ℝ):ℂ:=∑i:S,ε i*bidi e σ i

theorem actual_scalar_pair (ε:Pol) (e σ:ℝ):
    scalarPair ε e σ=2*(e:ℂ)*(σ:ℂ)*ε 2:=by
  simp [scalarPair,bidi_value,Collider.momentum,Collider.spatial,Fin.sum_univ_three]
  ring

/-- Actual one Weyl current coefficient before taking the squared
matrix element. Pair assignments q=0,1 contribute equally to the
parity-even energy detector; they also cancel the circular odd term
for an arbitrary complex polarization (not only real ε). -/
def weylPair (ε:Pol)(e:ℝ)(q:Spin):ℂ:=∑i:S,ε i*spinCurrent e q i

theorem actual_weyl_pair (ε:Pol)(e:ℝ)(ep:0≤e):
    weylPair ε e 0=2*(e:ℂ)*(ε 0-I*ε 1) ∧
    weylPair ε e 1=2*(e:ℂ)*(ε 0+I*ε 1):=by
  constructor <;>simp [weylPair,spinCurrent_value e ep,Fin.sum_univ_three] <;>ring

def scalarIntensity (ε:Pol)(e:ℝ):ℝ:= (Complex.normSq (scalarPair ε e 1)+
  Complex.normSq (scalarPair ε e (-1)))/2
def weylIntensity (ε:Pol)(e:ℝ):ℝ:= (∑q:Spin,Complex.normSq (weylPair ε e q))/2

theorem true_scalar_intensity (ε:Pol)(e:ℝ):
    scalarIntensity ε e=4*e^2*longitudinal ε:=by
  unfold scalarIntensity longitudinal
  rw [actual_scalar_pair,actual_scalar_pair]
  simp only [Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_neg,Complex.normSq_ofNat]
  norm_num
  ring <;>simp

theorem true_weyl_intensity (ε:Pol)(e:ℝ)(ep:0≤e):
    weylIntensity ε e=4*e^2*transverse ε:=by
  obtain ⟨A,B⟩:=actual_weyl_pair ε e ep
  unfold weylIntensity transverse
  simp only [Fin.sum_univ_two,A,B,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofNat]
  have P:=Collider.parallelogram (ε 0) (I*ε 1)
  simp [Complex.normSq_mul,Complex.normSq_I] at P
  norm_num
  nlinarith only [congrArg (fun x:ℝ=>e^2*x) P]
#print axioms actual_scalar_pair
#print axioms actual_weyl_pair
#print axioms true_scalar_intensity
#print axioms true_weyl_intensity
end AdS5CFT4.Gauge.RCurrentCollider
