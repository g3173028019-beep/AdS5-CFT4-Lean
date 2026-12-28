import AdS5CFT4.Gauge.ColliderKinematics
/-! Free scalar and Maxwell stress pair form factors in the actual
two-body rest frame. The sources are the Cartesian derivatives of
oppositely directed massless waves, including the real Lorentz
inverse metric in the Maxwell contraction. For identical bosons
the common phase-space factor 1/2 is explicit in intensity. -/
noncomputable section
namespace AdS5CFT4.Gauge.Collider
open Complex Matrix
open scoped BigOperators Topology

def scalarPair(E:Pol)(e:ℝ):ℂ:=∑i:S,∑j:S,E i j*
  (rayDerivative (momentum e 1) (spatial i)*rayDerivative (momentum e (-1)) (spatial j)+
   rayDerivative (momentum e (-1)) (spatial i)*rayDerivative (momentum e 1) (spatial j))

theorem scalar_form_factor(E:Pol)(e:ℝ):scalarPair E e=2*(e:ℂ)^2*E 2 2:=by
  simp only [scalarPair,rayDerivative_value,Fin.sum_univ_three]
  simp [momentum,spatial,Complex.I_mul_I]
  ring_nf
  simp [Complex.I_sq]

def scalarIntensity(E:Pol)(e:ℝ):ℝ:=Complex.normSq (scalarPair E e)/2
theorem scalar_intensity(E:Pol)(e:ℝ):scalarIntensity E e=2*e^4*axial E:=by
  rw [scalarIntensity,scalar_form_factor]
  simp only [Complex.normSq_mul,map_pow,Complex.normSq_ofReal]
  norm_num [axial]
  ring

/-- Two physical transverse polarizations, unit vectors in the
first and second spatial axes. Hence the covector has no time or
third-spatial component. -/
def polarization(q:Fin 2):Four→ℂ:=![0,if q=0 then 1 else 0,if q=1 then 1 else 0,0]

def fieldStrength(e σ:ℝ)(q:Fin 2)(μ ν:Four):ℂ:=
  rayDerivative (momentum e σ) μ*polarization q ν-
    rayDerivative (momentum e σ) ν*polarization q μ

theorem transverse_polarization(e σ:ℝ)(q:Fin 2):
    ∑μ:Four,(η μ:ℂ)*(momentum e σ μ:ℂ)*polarization q μ=0:=by
  fin_cases q <;>simp [Fin.sum_univ_four,η,momentum,polarization]

def vectorPair(E:Pol)(e:ℝ)(a b:Fin 2):ℂ:=∑i:S,∑j:S,E i j*
  (∑μ:Four,(η μ:ℂ)*
    (fieldStrength e 1 a (spatial i) μ*fieldStrength e (-1) b (spatial j) μ+
     fieldStrength e (-1) b (spatial i) μ*fieldStrength e 1 a (spatial j) μ))

theorem vector_diag0(E:Pol)(e:ℝ)(tr:E.trace=0):
    vectorPair E e 0 0=2*(e:ℂ)^2*(E 0 0-E 1 1):=by
  have T:E 2 2 = -(E 0 0+E 1 1):=by
    have H:E 0 0+E 1 1+E 2 2=0:=by simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_three] using tr
    exact eq_neg_of_add_eq_zero_right H
  simp [vectorPair,fieldStrength,rayDerivative_value,Fin.sum_univ_three,Fin.sum_univ_four,
    η,momentum,polarization,spatial,T]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem vector_diag1(E:Pol)(e:ℝ)(tr:E.trace=0):
    vectorPair E e 1 1=2*(e:ℂ)^2*(E 1 1-E 0 0):=by
  have T:E 2 2 = -(E 0 0+E 1 1):=by
    have H:E 0 0+E 1 1+E 2 2=0:=by simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_three] using tr
    exact eq_neg_of_add_eq_zero_right H
  simp [vectorPair,fieldStrength,rayDerivative_value,Fin.sum_univ_three,Fin.sum_univ_four,
    η,momentum,polarization,spatial,T]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem vector_offdiag(E:Pol)(e:ℝ)(s:E.IsSymm):
    vectorPair E e 0 1=4*(e:ℂ)^2*E 0 1 ∧ vectorPair E e 1 0=4*(e:ℂ)^2*E 0 1:=by
  have S:E 1 0=E 0 1:=congrArg (fun A:Pol=>A 0 1) s
  constructor <;>simp [vectorPair,fieldStrength,rayDerivative_value,Fin.sum_univ_three,Fin.sum_univ_four,
    η,momentum,polarization,spatial,S] <;>ring_nf <;>simp [Complex.I_sq] <;>ring

def vectorIntensity(E:Pol)(e:ℝ):ℝ:=(∑a:Fin 2,∑b:Fin 2,Complex.normSq (vectorPair E e a b))/2
theorem vector_intensity(E:Pol)(e:ℝ)(s:E.IsSymm)(tr:E.trace=0):
    vectorIntensity E e=8*e^4*tensor E:=by
  obtain ⟨A,B⟩:=vector_offdiag E e s
  unfold vectorIntensity tensor
  simp only [Fin.sum_univ_two,vector_diag0 E e tr,vector_diag1 E e tr,A,B,
    Complex.normSq_mul,map_pow,Complex.normSq_ofReal]
  rw [show E 1 1-E 0 0=-(E 0 0-E 1 1) by ring,Complex.normSq_neg]
  norm_num
  ring

#print axioms scalar_form_factor
#print axioms scalar_intensity
#print axioms transverse_polarization
#print axioms vector_diag0
#print axioms vector_diag1
#print axioms vector_offdiag
#print axioms vector_intensity
end AdS5CFT4.Gauge.Collider
