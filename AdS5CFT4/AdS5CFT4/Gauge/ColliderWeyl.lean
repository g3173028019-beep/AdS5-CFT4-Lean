import AdS5CFT4.Gauge.ColliderKinematics
/-! Actual two-component left Weyl spinors and the symmetric stress
bilinear. Opposite detector assignments exchange the particle and
antiparticle; both assignments are included because both carry the
same positive energy. This removes the helicity-odd interference
even for complex stress polarization. -/
noncomputable section
namespace AdS5CFT4.Gauge.Collider
open Complex Matrix
open scoped BigOperators
abbrev Spin:=Fin 2
def pauli (i:S):Matrix Spin Spin ℂ:=![!![0,1;1,0],!![0,-Complex.I;Complex.I,0],!![1,0;0,-1]] i
def other(q:Spin):Spin:=if q=0 then 1 else 0
def sign(q:Spin):ℝ:=if q=0 then 1 else -1
def spinor(e:ℝ)(q:Spin):Spin→ℂ:=fun a=>if a=q then (Real.sqrt (2*e):ℂ) else 0
def spinCurrent(e:ℝ)(q:Spin)(i:S):ℂ:=
  ∑a:Spin,∑b:Spin,star (spinor e q a)*pauli i a b*spinor e (other q) b

theorem Weyl_on_shell(e:ℝ)(q:Spin):
    ((e:ℂ)•(1:Matrix Spin Spin ℂ)-((sign q*e:ℝ):ℂ)•pauli 2)*ᵥspinor e q=0:=by
  ext a
  fin_cases q <;>fin_cases a <;>
    simp [spinor,pauli,sign,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply] <;>ring

theorem spin_normalization(e:ℝ)(q:Spin)(ep:0≤e):
    ∑a:Spin,Complex.normSq (spinor e q a)=2*e:=by
  fin_cases q <;>simp [spinor,Fin.sum_univ_two,Complex.normSq_ofReal,Real.mul_self_sqrt ep]

theorem spinCurrent_value(e:ℝ)(ep:0≤e)(q:Spin)(i:S):
    spinCurrent e q i=
      (2*(e:ℂ))* (![1,if q=0 then -Complex.I else Complex.I,0]:S→ℂ) i:=by
  have A:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:(0:ℝ)≤2)
  have B:((Real.sqrt e:ℝ):ℂ)^2=(e:ℂ):=by exact_mod_cast Real.sq_sqrt ep
  fin_cases q <;>fin_cases i <;>
    simp [spinCurrent,Fin.sum_univ_two,spinor,pauli,other] <;>
    ring_nf <;>simp [A,B] <;>ring

/-- The original factor i derivative difference in the symmetrized
Weyl stress insertion; the two creation waves have opposite
spatial momenta. -/
def bidi(e σ:ℝ)(j:S):ℂ:=Complex.I*(rayDerivative (momentum e (-σ)) (spatial j)-
  rayDerivative (momentum e σ) (spatial j))
theorem bidi_value(e σ:ℝ)(j:S):bidi e σ j=
    (momentum e σ (spatial j):ℂ)-(momentum e (-σ) (spatial j):ℂ):=by
  unfold bidi
  rw [rayDerivative_value,rayDerivative_value]
  ring_nf
  simp [Complex.I_sq]

def weylPair(E:Pol)(e:ℝ)(q:Spin):ℂ:=∑i:S,∑j:S,E i j*
  (spinCurrent e q i*bidi e (sign q) j+spinCurrent e q j*bidi e (sign q) i)/4

theorem weyl_form_factor(E:Pol)(e:ℝ)(ep:0≤e)(s:E.IsSymm):
    weylPair E e 0=2*(e:ℂ)^2*(E 0 2-Complex.I*E 1 2) ∧
    weylPair E e 1= -2*(e:ℂ)^2*(E 0 2+Complex.I*E 1 2):=by
  have s02:E 2 0=E 0 2:=congrArg (fun A:Pol=>A 0 2) s
  have s12:E 2 1=E 1 2:=congrArg (fun A:Pol=>A 1 2) s
  constructor <;>
    simp [weylPair,bidi_value,spinCurrent_value e ep,sign,momentum,spatial,
      Fin.sum_univ_three,s02,s12] <;>ring

def weylIntensity(E:Pol)(e:ℝ):ℝ:=(∑q:Spin,Complex.normSq (weylPair E e q))/2
theorem weyl_intensity(E:Pol)(e:ℝ)(ep:0≤e)(s:E.IsSymm):
    weylIntensity E e=4*e^4*mixed E:=by
  obtain ⟨A,B⟩:=weyl_form_factor E e ep s
  unfold weylIntensity mixed
  simp only [Fin.sum_univ_two,A,B]
  simp only [Complex.normSq_mul,map_pow,Complex.normSq_ofReal,Complex.normSq_neg]
  have P:=parallelogram (E 0 2) (Complex.I*E 1 2)
  simp [Complex.normSq_mul,Complex.normSq_I] at P
  norm_num
  nlinarith only [congrArg (fun z:ℝ=>e^4*z) P]

#print axioms Weyl_on_shell
#print axioms spin_normalization
#print axioms spinCurrent_value
#print axioms bidi_value
#print axioms weyl_form_factor
#print axioms weyl_intensity
end AdS5CFT4.Gauge.Collider
