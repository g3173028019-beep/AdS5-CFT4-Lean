import AdS5CFT4.SUSY.FreeCurrentRows
import AdS5CFT4.SUSY.StressChiral

/-! # The entire twist-two conformal tower obeys the integer Legendre recursion
Derived directly from the genuine complex Gauss coefficients in their
convergence disk. The two starting waves are the true ₂F₁ logarithms;
no postulated second solution or spin-by-spin fit. -/
open Filter Finset Real
open scoped ENNReal Topology
noncomputable section
namespace AdS5CFT4.SUSY.FreeCurrents
open PositiveBlock Blocks TwistFour

def sh {α:Type*}[Zero α](f:ℕ→α):ℕ→α
  | 0=>0
  | n+1=>f n

theorem sh_one (l j:ℕ):
    sh (B (l+1)) j=B l j*j/(2*l+j+2):=by
  cases j with
  | zero=>simp [sh]
  | succ j=>rw [sh,shift_one];push_cast;ring_nf

theorem sh_two (l j:ℕ):
    sh (sh (B (l+2))) j=B l j*(j:ℝ)*(j-1)/((2*l+j+2)*(2*l+j+3)):=by
  cases j with
  | zero=>simp [sh]
  | succ j=>cases j with
    | zero=>simp [sh]
    | succ j=>rw [sh,sh,shift_two];push_cast;ring_nf

theorem recursion (l j:ℕ):
    (l+2:ℝ)*sh (sh (B (l+2))) j=(2*l+3)*(2*B (l+1) j-sh (B (l+1)) j)-(l+1)*B l j:=by
  rw [sh_two,sh_one,left_ratio];field_simp <;>ring

def Fg (l:ℕ)(z:ℂ):=(gauss ((l:ℂ)+1) ((l:ℂ)+1) (2*((l:ℂ)+1))).sum z
def q (l:ℕ)(z:ℂ):=z^(l+1)*Fg l z/(A l:ℂ)
def t (f:ℕ→ℝ)(z:ℂ)(j:ℕ):=z^j*(f j:ℂ)
def v (l:ℕ)(z:ℂ):=Fg l z/(A l:ℂ)

theorem series {z:ℂ}(h:‖z‖<1)(l:ℕ):HasSum (t (B l) z) (v l z):=by
  have S:‖z‖ₑ<1:=by exact ENNReal.coe_lt_one_iff.mpr (by exact_mod_cast h)
  have P:=powers (gauss ((l:ℂ)+1) ((l:ℂ)+1) (2*((l:ℂ)+1)))
    (S.trans_le (gauss_radius _ _ _ (by convert regular (h:=(l:ℝ)+1) (by positivity) using 1 <;>push_cast <;>ring)))
  have M(j:ℕ):(gauss ((l:ℂ)+1) ((l:ℂ)+1) (2*((l:ℂ)+1))).coeff j=(A l:ℂ)*(B l j:ℂ):=by
    have J:=complex_coeff (h:=(l:ℝ)+1) (by positivity) j
    rw [coefficient] at J;push_cast at J;exact J.symm
  apply (P.mul_right ((A l:ℂ)⁻¹)).congr_fun
  intro j;rw [M];unfold t;field_simp [Complex.ofReal_ne_zero.mpr (Apos l).ne']

theorem shifts {f:ℕ→ℝ}{z a:ℂ}(H:HasSum (t f z) a):HasSum (t (sh f) z) (z*a):=by
  rw [←hasSum_nat_add_iff' 1,sum_range_one];simp only [t,sh,pow_zero,Complex.ofReal_zero,mul_zero,sub_zero]
  apply (H.mul_left z).congr_fun;intro j;unfold t;rw [pow_succ];ring

theorem F_rec {z:ℂ}(h:‖z‖<1)(l:ℕ):((l:ℂ)+2)*z^2*v (l+2) z=
    (2*l+3)*(2-z)*v (l+1) z-(l+1)*v l z:=by
  have L:=((shifts (shifts (series h (l+2)))).mul_left ((l:ℂ)+2))
  have R:=(((((series h (l+1)).mul_left 2).sub (shifts (series h (l+1)))).mul_left (2*(l:ℂ)+3))).sub ((series h l).mul_left ((l:ℂ)+1))
  have E (j:ℕ):((l:ℂ)+2)*t (sh (sh (B (l+2)))) z j=
      (2*l+3)*(2*t (B (l+1)) z j-t (sh (B (l+1))) z j)-(l+1)*t (B l) z j:=by
    have K:=congrArg Complex.ofReal (recursion l j);push_cast at K
    unfold t;linear_combination (z^j)*K
  have V:=(L.congr_fun (fun j↦(E j).symm)).unique R
  linear_combination V

theorem wave_rec {z:ℂ}(h:‖z‖<1)(n:z≠0)(l:ℕ):((l:ℂ)+2)*q (l+2) z=
    (2*l+3)*(2/z-1)*q (l+1) z-(l+1)*q l z:=by
  have K:=F_rec h l
  have U(j:ℕ):q j z=z^(j+1)*v j z:=by unfold q v;ring
  simp only [U,Nat.add_assoc] 
  rw [show l+(2+1)=l+1+2 by omega,show l+(1+1)=l+1+1 by omega,pow_add,pow_succ]
  field_simp [n];linear_combination z^(l+1)*z*K

#print axioms wave_rec
end AdS5CFT4.SUSY.FreeCurrents
