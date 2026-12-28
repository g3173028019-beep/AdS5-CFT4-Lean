import AdS5CFT4.Perturbative.SixTraceCubic
/-! Real finite-color two-loop spectral pencil of the selected
six-field active sector. BKS Eq.(4.5/6) is the physical source
input; its actual commutator basis is independently converted
and the ENTIRE determinant
of the truncated operator is evaluated. Its linear correction
agrees with Eq.(4.10); higher t coefficients belong only to the
truncated pencil, not to physical higher-loop dilatation. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Matrix
open scoped BigOperators
def D2Mat {R:Type*}[CommRing R](n:R):Matrix (Fin 3) (Fin 3) R:=
  !![8*n,-4*n,8;-4*n,12*n,-24;8,-4,12*n]

/-- Original commutator basis O1=-U+V,O2=-2V,O3=-2W. -/
def basisChange {R:Type*}[CommRing R]:Matrix (Fin 3) (Fin 3) R:=
  !![-1,0,0;1,-2,0;0,0,-2]

def D4Mat {R:Type*}[CommRing R](n:R):Matrix (Fin 3) (Fin 3) R:=
  !![-16-28*n^2,8+24*n^2,-72*n;48+20*n^2,-24-40*n^2,152*n;-56*n,48*n,-64-48*n^2]

def source2 {R:Type*}[CommRing R](n:R):Matrix (Fin 3) (Fin 3) R:=
  !![12*n,-2*n,6;-8*n,8*n,-4;16,-16,12*n]
def source4 {R:Type*}[CommRing R](n:R):Matrix (Fin 3) (Fin 3) R:=
  !![-52*n^2-24,4*n^2+24,-52*n;48*n^2+16,-16*n^2-16,48*n;
      -144*n,80*n,-48*n^2-64]
theorem source_basis2 {R:Type*}[CommRing R](n:R):
    D2Mat n*basisChange=basisChange*(source2 n).transpose:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D2Mat,basisChange,source2,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem source_basis4 {R:Type*}[CommRing R](n:R):
    D4Mat n*basisChange=basisChange*(source4 n).transpose:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D4Mat,basisChange,source4,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

def pencil {R:Type*}[Field R](n t:R):Matrix (Fin 3) (Fin 3) R:=
  (4*n)⁻¹ • D2Mat n+(t/(4*n^2)) • D4Mat n
def char {R:Type*}[Field R](n t x:R):R:=(x • (1:Matrix (Fin 3) (Fin 3) R)-pencil n t).det
def p0 {R:Type*}[Field R](n x:R):R:=x^3-8*x^2+(20-10/n^2)*x-(15-10/n^2)
def p1 {R:Type*}[Field R](n x:R):R:=(29+26/n^2)*x^2-(141-54/n^2)*x+(150-100/n^2)
def p2 {R:Type*}[Field R](n x:R):R:=(244-316/n^2+160/n^4)*x-480+560/n^2-160/n^4
def p3 {R:Type*}[Field R](n:R):R:=480-800/n^2+320/n^4

theorem exact_characteristic {R:Type*}[Field R][CharZero R]{n:R}(h:n≠0)(t x:R):
    char n t x=p0 n x+t*p1 n x+t^2*p2 n x+t^3*p3 n:=by
  unfold char pencil D2Mat D4Mat p0 p1 p2 p3
  rw [Matrix.det_fin_three]
  simp [Matrix.one_apply]
  field_simp [h]
  ring

theorem one_loop_pencil (n x:ℝ)(h:n≠0):
    AdS5CFT4.Perturbative.SixMix.cubic n (2*n*x)=(2*n)^3*p0 n x:=by
  unfold AdS5CFT4.Perturbative.SixMix.cubic p0
  field_simp [h]
  ring
#print axioms source_basis2
#print axioms source_basis4
#print axioms exact_characteristic
end AdS5CFT4.SUSY.SixImpurity
