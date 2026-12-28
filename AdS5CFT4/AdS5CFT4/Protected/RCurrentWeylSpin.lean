import AdS5CFT4.SUSY.Lorentz
import AdS5CFT4.Protected.MaxwellSourceMass
/-! # The actual chiral spin contraction in the free R-current two-point function
Euclidean σ=(1,iσ⃗) is obtained by rotating the spatial part of the SUSY
lane's Pauli map; its barred partner uses the opposite spatial sign.
The two-component one-loop trace is evaluated, not replaced with a
tabulated Weyl/complex-scalar ratio. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.RCurrent
open Real Matrix AdS5CFT4.SUSY
open MaxwellSource
open scoped Matrix

def euclidean (x:Idx→ℝ):Bispinor:=pauli ⟨x 0,0,0,0⟩+Complex.I • pauli ⟨0,x 1,x 2,x 3⟩
def barred (x:Idx→ℝ):Bispinor:=pauli ⟨x 0,0,0,0⟩-Complex.I • pauli ⟨0,x 1,x 2,x 3⟩
def basis (i:Idx):Idx→ℝ:=fun j=>if i=j then 1 else 0

private lemma basis_cast (i j:Idx):(basis i j:ℂ)=(if i=j then 1 else 0):=by by_cases h:i=j <;> simp [basis,h]

private lemma tracePair (x y:Idx→ℝ): (euclidean x*barred y).trace =
    2*(∑ i:Idx,(x i:ℂ)*(y i:ℂ)):=by
  apply Complex.ext <;> simp [euclidean,barred,pauli,Matrix.trace,Matrix.mul_apply,Matrix.smul_apply,
    Fin.sum_univ_two,Fin.sum_univ_four,smul_eq_mul,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im] <;> ring

private lemma Clifford (x y:Idx→ℝ):
    barred x*euclidean y+barred y*euclidean x=(2*(∑ i:Idx,(x i:ℂ)*(y i:ℂ))) • (1:Bispinor):=by
  ext i j;fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [euclidean,barred,pauli,Matrix.trace,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_two,Fin.sum_univ_four,
      smul_eq_mul,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;> ring

private lemma sqSpin (x:Idx→ℝ):euclidean x*barred x=(∑ i:Idx,(x i:ℂ)^2) • (1:Bispinor):=by
  ext i j;fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [euclidean,barred,pauli,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_two,Fin.sum_univ_four,
      smul_eq_mul,pow_two,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;> ring

theorem trace_four (x:Idx→ℝ) (i j:Idx):
    (euclidean (basis i)*barred x*euclidean (basis j)*barred x).trace =
    4*(x i:ℂ)*(x j:ℂ)-2*(eta i j:ℂ)*(∑ k:Idx,(x k:ℂ)^2):=by
  have H:=Clifford x (basis j)
  have B: (∑ k:Idx,(x k:ℂ)*(basis j k:ℂ))=(x j:ℂ):=by simp [basis_cast,mul_ite]
  rw [B] at H
  have K:barred x*euclidean (basis j)=(2*(x j:ℂ)) • (1:Bispinor)-barred (basis j)*euclidean x:=eq_sub_of_add_eq H
  rw [Matrix.mul_assoc (euclidean (basis i)) (barred x),K,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.trace_smul,tracePair,←Matrix.mul_assoc (euclidean (basis i)) (barred (basis j)),
    Matrix.mul_assoc _ (euclidean x),sqSpin,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,tracePair]
  simp [basis_cast,eta,ite_mul,mul_ite,smul_eq_mul];by_cases e:i=j <;> simp [e] <;> ring

/-- The Weyl propagator carries 1/(2π²) before σ̄·x/|x|⁴. The closed
fermion loop gives the minus sign with the Euclidean current convention. -/
def weylWick (x:E4) (i j:Idx):ℂ:=
   -(euclidean (basis i)*barred (fun k=>x k)*euclidean (basis j)*barred (fun k=>x k)).trace /
     (((2*π^2:ℝ):ℂ)^2*((‖x‖:ℝ):ℂ)^8)

end AdS5CFT4.Protected.Witten.RCurrent
#print axioms AdS5CFT4.Protected.Witten.RCurrent.trace_four
