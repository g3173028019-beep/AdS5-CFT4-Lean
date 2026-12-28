import AdS5CFT4.Moduli.CoulombLandauCompactFields
/-! Actual two-color broken SYM sub-sector: real Cartan photon,
one constant scalar Cartan separation M, a physical off-diagonal
complex scalar in an orthogonal internal direction. The field is
not the eaten longitudinal (parallel-vev) scalar. All entries are
actual smooth spacetime functions with original matrix derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Gauge Matrix LandauW Complex Finset
open scoped Matrix BigOperators

def diagonalRoot(b:Smooth):Colour 2 Smooth:=!![b,0;0,-b]
def offRoot(z:Smooth):Colour 2 Smooth:=!![0,z;-star z,0]
def halfCharge(e:ℝ):Smooth:=const (Complex.I*(e:ℂ)/2)
def fullCharge(e:ℝ):Smooth:=const (Complex.I*(e:ℂ))
def D(μ:Space)(z:Smooth):Smooth:=continuum.partialD μ z

theorem doubled_charge(e:ℝ):2*halfCharge e=fullCharge e:=by
  ext p
  change (2:ℂ)*(Complex.I*(e:ℂ)/2)=Complex.I*(e:ℂ)
  ring

theorem star_half_charge(e:ℝ):star (halfCharge e)= -halfCharge e:=by
  rw [halfCharge,star_const,←const_neg]
  congr 1
  simp [Complex.star_def,map_div₀,map_mul] <;>ring

theorem actual_diagonal_comm(b c:Smooth):bracket (diagonalRoot b) (diagonalRoot c)=0:=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>simp [bracket,diagonalRoot,Matrix.mul_apply,Fin.sum_univ_two] <;>ring

theorem actual_compact_diag(b:Smooth)(h:star b= -b):(diagonalRoot b)ᴴ= -diagonalRoot b:=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>simp [diagonalRoot,h]

theorem actual_compact_off(z:Smooth):(offRoot z)ᴴ= -offRoot z:=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>simp [offRoot]

theorem actual_diagonal_off_comm(b z:Smooth)(hb:star b= -b):
    bracket (diagonalRoot b) (offRoot z)=offRoot (2*b*z):=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>
    simp [bracket,diagonalRoot,offRoot,Matrix.mul_apply,Fin.sum_univ_two,star_mul,hb] <;>ring

theorem actual_diag_der(μ:Space)(b:Smooth):
    entryD continuum μ (diagonalRoot b)=diagonalRoot (D μ b):=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>
    simp [diagonalRoot,entryD_apply,D]

theorem actual_off_der(μ:Space)(z:Smooth):
    entryD continuum μ (offRoot z)=offRoot (D μ z):=by
  have h:continuum.partialD μ (star z)=star (continuum.partialD μ z):=smoothD_star μ z
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>
    simp [offRoot,entryD_apply,D,h]

theorem off_add(z w:Smooth):offRoot (z+w)=offRoot z+offRoot w:=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>simp [offRoot,star_add] <;>ring

theorem diagonal_sub(z w:Smooth):diagonalRoot (z-w)=diagonalRoot z-diagonalRoot w:=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>simp [diagonalRoot] <;>ring

def photon(e:ℝ)(A:Space→Smooth):Connection 2 Smooth:=fun μ=>diagonalRoot (halfCharge e*A μ)
def vacuum(M:ℝ):Colour 2 Smooth:=diagonalRoot (halfCharge M)
def scalarFields(M:ℝ)(z:Smooth):ScalarLabel→Colour 2 Smooth:=fun i=>
  if i=0 then vacuum M else if i=1 then offRoot z else 0

def photonF(A:Space→Smooth)(μ ν:Space):Smooth:=D μ (A ν)-D ν (A μ)
def chargedD(e:ℝ)(A:Space→Smooth)(μ:Space)(z:Smooth):Smooth:=D μ z+fullCharge e*A μ*z

theorem physical_photon_compact(e:ℝ)(A:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(μ:Space):
    (photon e A μ)ᴴ= -photon e A μ:=by
  apply actual_compact_diag
  rw [star_mul,star_half_charge,hA]
  ring

theorem physical_scalar_compact(M:ℝ)(z:Smooth)(i:ScalarLabel):
    (scalarFields M z i)ᴴ= -scalarFields M z i:=by
  unfold scalarFields
  split_ifs
  · exact actual_compact_diag _ (star_half_charge M)
  · exact actual_compact_off _
  · simp

theorem halfCharge_der(μ:Space)(e:ℝ):D μ (halfCharge e)=0:=by unfold D halfCharge;exact d_constant _ _

theorem actual_cartan_F(e:ℝ)(A:Space→Smooth)(μ ν:Space):
    curv continuum (photon e A) μ ν=diagonalRoot (halfCharge e*photonF A μ ν):=by
  unfold curv photon
  rw [actual_diagonal_comm,add_zero,actual_diag_der,actual_diag_der,←diagonal_sub]
  congr 1
  unfold photonF D
  rw [continuum.leibniz,continuum.leibniz,show continuum.partialD μ (halfCharge e)=0 from halfCharge_der μ e,
    show continuum.partialD ν (halfCharge e)=0 from halfCharge_der ν e]
  ring

theorem actual_cov_vac(e M:ℝ)(A:Space→Smooth)(μ:Space):
    cov continuum (photon e A) μ (vacuum M)=0:=by
  unfold cov photon vacuum
  rw [actual_diagonal_comm,actual_diag_der,halfCharge_der,add_zero]
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>simp [diagonalRoot]

theorem actual_cov_charged(e:ℝ)(A:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(μ:Space)(z:Smooth):
    cov continuum (photon e A) μ (offRoot z)=offRoot (chargedD e A μ z):=by
  have hb:star (halfCharge e*A μ)= -(halfCharge e*A μ):=by rw [star_mul,star_half_charge,hA];ring
  unfold cov photon chargedD
  rw [actual_off_der,actual_diagonal_off_comm _ _ hb,←off_add]
  congr 1
  rw [←mul_assoc (2:Smooth),doubled_charge]

theorem actual_w_mass_bracket(M:ℝ)(z:Smooth):
    bracket (vacuum M) (offRoot z)=offRoot (fullCharge M*z):=by
  rw [vacuum,actual_diagonal_off_comm _ _ (star_half_charge M),doubled_charge]

theorem actual_off_pair(z:Smooth):
    pair (offRoot z) (offRoot z)= -2*z*star z:=by
  simp [pair,offRoot,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem actual_diagonal_pair(z:Smooth):
    pair (diagonalRoot z) (diagonalRoot z)=2*z^2:=by
  simp [pair,diagonalRoot,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
  ring

#print axioms actual_cartan_F
#print axioms actual_cov_charged
#print axioms actual_w_mass_bracket
#print axioms actual_off_pair
end AdS5CFT4.Moduli.ScalarPhoton
