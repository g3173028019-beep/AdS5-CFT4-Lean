import AdS5CFT4.Localization.DyonicSchwingerPositive
import AdS5CFT4.Localization.DyonicSchwingerPoisson
/-! Wilson charge representative of the true three-Schwinger kernel.
The parallel charge line n=0 is absent. Exact row Poisson makes the
extra t₃ scale part of the physical exponential, distinct from
ordinary Eisenstein/DGW local theta. -/
noncomputable section
open Real Complex UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.Localization.DyonicSchwinger
open IIBR4Lattice DGWLattice

def electricPref(y t1 t2 t3:ℝ)(n:ℤ):ℝ:=
  if n=0 then 0 else Real.exp (-t1*y/π-π*y*(t2+t3)*(n:ℝ)^2)
def fourierWeight(y t2:ℝ)(k:ℤ):ℝ:=Real.exp (-π*y/t2*(k:ℝ)^2)
def phase(x:ℝ)(n k:ℤ):ℂ:=Complex.exp (2*π*Complex.I*(n:ℂ)*(k:ℂ)*x)

theorem charge_one:charge (1:SL(2,ℤ))= ![0,1]:=by
  funext j;fin_cases j <;>simp [charge,Matrix.one_apply]

theorem cost_coordinate{y:ℝ}(Y:0<y)(x:ℝ)(n m:ℤ):
    cost (point x y Y) ![n,m]=π/y*(((n:ℝ)*x+m)^2+((n:ℝ)*y)^2):=by
  rw [cost_explicit]
  unfold point
  norm_num [Complex.sq_norm,Complex.normSq_apply]
  <;>ring

theorem electric_heat {y:ℝ}(Y:0<y)(x t1 t2 t3:ℝ)(n m:ℤ):
    heat 1 (point x y Y) t1 t2 t3 ![n,m]=
      electricPref y t1 t2 t3 n*Real.exp (-π*(t2/y)*((n:ℝ)*x+m)^2):=by
  unfold heat electricPref
  rw [charge_one]
  have E:pairing ![0,1] ![n,m]=n:=by simp [pairing]
  rw [E,cost_coordinate Y x,cost_coordinate Y x]
  by_cases A:n=0
  · simp [A]
  · rw [if_neg A,if_neg A,←Real.exp_add]
    norm_num
    field_simp [Y.ne',Real.pi_ne_zero] <;>push_cast <;>ring

theorem electric_poisson_row {y t2:ℝ}(Y:0<y)(T:0<t2)(x t1 t3:ℝ)(n:ℤ):
    (∑'m:ℤ,(heat 1 (point x y Y) t1 t2 t3 ![n,m]:ℂ))=
      ((Real.sqrt (t2/y):ℂ)⁻¹)*(electricPref y t1 t2 t3 n:ℂ)*
        ∑'k:ℤ,(fourierWeight y t2 k:ℂ)*phase x n k:=by
  simp_rw [electric_heat Y x,Complex.ofReal_mul,Complex.ofReal_exp]
  rw [tsum_mul_left]
  have A:0<t2/y:=div_pos T Y
  have E(m:ℤ):((-π*(t2/y)*((n:ℝ)*x+(m:ℝ))^2:ℝ):ℂ)=
      -π*((t2/y:ℝ):ℂ)*((m:ℂ)+((n:ℝ)*x:ℝ))^2:=by push_cast;ring
  simp_rw [E]
  rw [shifted_poisson A ((n:ℝ)*x)]
  have Q:(∑'k:ℤ,Complex.exp (-π/((t2/y:ℝ):ℂ)*(k:ℂ)^2+2*π*Complex.I*((n:ℝ)*x:ℝ)*(k:ℂ)))=
      ∑'k:ℤ,(fourierWeight y t2 k:ℂ)*phase x n k:=by
    apply tsum_congr;intro k
    unfold fourierWeight phase
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    field_simp [show (t2:ℂ)≠0 by exact_mod_cast T.ne',show (y:ℂ)≠0 by exact_mod_cast Y.ne']
  rw [Q]
  ring

#print axioms electric_heat
#print axioms electric_poisson_row
end AdS5CFT4.Localization.DyonicSchwinger
