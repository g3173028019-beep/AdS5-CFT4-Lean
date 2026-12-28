import AdS5CFT4.Moduli.RGDiskWallPotential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Actual SL(6)/SO(6) 2+4 diagonal matrix of the Coulomb disk
truncation; independent trace kinetic and gauged potential readout.
This ties the canonical scalar and the ten-dimensional metric
eigenvalues to the SAME matrix, rather than assume its scalar potential. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB
open Real Matrix
abbrev M6:=Matrix (Fin 6) (Fin 6) ℝ
def eig(x:ℝ)(i:Fin 6):ℝ:=if i.1<2 then x^2 else x⁻¹
def eigInv(x:ℝ)(i:Fin 6):ℝ:=if i.1<2 then x⁻¹^2 else x
def T(x:ℝ):M6:=diagonal (eig x)
def Ti(x:ℝ):M6:=diagonal (eigInv x)
def Te(x dx:ℝ):M6:=diagonal (fun i=>if i.1<2 then 2*x*dx else -dx/x^2)
theorem actual_det {x:ℝ}(xp:0<x):(T x).det=1:=by
  rw [T,det_diagonal];norm_num [eig,Fin.prod_univ_succ];field_simp [xp.ne'] <;>ring
theorem actual_inverse {x:ℝ}(xp:0<x):T x*Ti x=1:=by
  rw [T,Ti,diagonal_mul_diagonal]
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [eig,eigInv,diagonal_apply,one_apply]
  all_goals field_simp [xp.ne'] <;>ring
theorem actual_jet {X:ℝ→ℝ}{u dx:ℝ}(xp:0<X u)(h:HasDerivAt X dx u)(i j:Fin 6):
    HasDerivAt (fun t=>T (X t) i j) (Te (X u) dx i j) u:=by
  unfold T Te eig;simp only [diagonal_apply];split_ifs
  all_goals try exact hasDerivAt_const _ _
  · exact (h.pow 2).congr_deriv (by ring)
  · exact h.inv xp.ne'
def kineticDensity(x dx:ℝ):ℝ:=trace (Ti x*Te x dx*Ti x*Te x dx)/4
theorem actual_kinetic {x:ℝ}(xp:0<x)(dx:ℝ):kineticDensity x dx=3*(dx/x)^2:=by
  unfold kineticDensity Ti Te
  simp [diagonal_mul_diagonal,trace,diagonal_apply,eigInv,Fin.sum_univ_succ]
  field_simp [xp.ne'] <;>ring
theorem canonical_kinetic {x:ℝ}(xp:0<x)(dx:ℝ):
    kineticDensity x dx=(deriv φ x*dx)^2/2:=by
  rw [actual_kinetic xp,(φ_jet xp).deriv]
  have sq:(sqrt (6:ℝ))^2=6:=by norm_num
  calc _= (6:ℝ)*(dx/x)^2/2:=by ring
    _=_:=by rw [mul_pow,div_pow,div_pow,sq];ring
def gaugedPotential(L x:ℝ):ℝ:=(2*trace (T x*T x)-trace (T x)^2)/(2*L^2)
theorem literal_potential {x L:ℝ}(xp:0<x)(lp:0<L):
    gaugedPotential L x= -4/(L^2*x^2)-8*x/L^2:=by
  unfold gaugedPotential T
  simp [diagonal_mul_diagonal,trace,diagonal_apply,eig,Fin.sum_univ_succ]
  field_simp [xp.ne',lp.ne'] <;>ring
theorem canonical_potential {x L:ℝ}(xp:0<x)(lp:0<L):
    gaugedPotential L x=V L (φ x):=by
  rw [literal_potential xp lp]
  have s:0<sqrt (6:ℝ):=by positivity
  have er:φ x/sqrt 6=log x:=by unfold φ;field_simp [s.ne']
  have ex:exp (-φ x/sqrt 6)=1/x:=by rw [neg_div,er,exp_neg,exp_log xp,one_div]
  have ex2:exp (2*φ x/sqrt 6)=x^2:=by rw [mul_div_assoc,er,two_mul,exp_add,exp_log xp,pow_two]
  unfold V U U1;rw [ex,ex2]
  have sq:(sqrt (6:ℝ))^2=6:=by norm_num
  field_simp [xp.ne',lp.ne',s.ne'];ring_nf;rw [sq];ring
#print axioms actual_det
#print axioms actual_jet
#print axioms canonical_kinetic
#print axioms canonical_potential
end AdS5CFT4.Moduli.RGWall.Disk.CB
