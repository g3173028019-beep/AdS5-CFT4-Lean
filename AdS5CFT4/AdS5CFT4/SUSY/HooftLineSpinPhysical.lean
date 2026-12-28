import AdS5CFT4.SUSY.HooftLineSpinDirac
import AdS5CFT4.SUSY.HooftLineColor
import AdS5CFT4.SUSY.DyonClifford
/-! Original ten-dimensional Clifford matrices in an orthonormal
product frame: radial X, transverse sphere Y,Z, and internal Higgs H.
The reduced Hermitian-Cartan convention uses i ad(Φ) in the
anti-Hermitian angular Dirac operator. Curvature of spin frame
is confined to the YZ plane. Nothing assumes independent
commuting angular and Yukawa masses. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftSpin
open Dyon AdS5CFT4.SUSY.HooftLine
def spinCh:M32:=Complex.I • (Y*Z)
lemma ch_sq:spinCh*spinCh=1:=by
 unfold spinCh
 rw [smul_mul_smul,Complex.I_mul_I,spatial_pair_sq 2 3 (by decide) (by decide) (by decide)]
 simp
lemma ch_Y_anti:spinCh*Y= -(Y*spinCh):=by
 unfold spinCh
 simp only [smul_mul_assoc,mul_smul_comm,←smul_neg]
 rw [show Y*Z*Y=Y*(Z*Y) by noncomm_ring,dg_anti 3 2 (by decide)]
 noncomm_ring
lemma H_ch_comm:H*spinCh=spinCh*H:=by
 simp only [spinCh,mul_smul_comm,smul_mul_assoc]
 have HY:H*Y= -(Y*H):=dg_anti 4 2 (by decide)
 have HZ:H*Z= -(Z*H):=dg_anti 4 3 (by decide)
 rw [←mul_assoc,HY,neg_mul,mul_assoc,HZ,mul_neg,neg_neg,←mul_assoc]
def spinConn(u:ℝ):M32:=(((omega12 u 1:ℝ):ℂ)/2) • (Y*Z)
-- Same true measured connection as in the 2x2 spin frame,
-- but now with the original ten-dimensional gamma matrices.
def angleMatrix(p m u:ℝ):M32:=
 (1/(2*(spinA u:ℂ))) • (Z*(((Complex.I*((m-p*u:ℝ):ℂ)) • (1:M32))+spinConn u))
theorem original_angle_matrix(p m:ℝ){u:ℝ}(h:0<u)(k:u<1):
 angleMatrix p m u=(spinB u:ℂ) • Y+(Complex.I*(spinC p m u:ℂ)) • Z:=by
 have A:(spinA u:ℂ)≠0:=by exact_mod_cast (spinA_pos h k).ne'
 unfold angleMatrix spinConn
 simp only [omega12,Matrix.cons_val_one,mul_add,mul_smul_comm,mul_one,smul_add,smul_smul]
 have H:Z*(Y*Z)= -Y:=by
  rw [←mul_assoc,dg_anti 3 2 (by decide),neg_mul,mul_assoc,spaceSq 3 (by decide),mul_one]
 rw [H,smul_neg]
 rw [←neg_smul]
 have F:1/(2*(spinA u:ℂ))*(Complex.I*((m-p*u:ℝ):ℂ))=Complex.I*(spinC p m u:ℂ):=by
  unfold spinC;push_cast;ring
 rw [F]
 have E:-(1/(2*(spinA u:ℂ))*(((omega12 u 1:ℝ):ℂ)/2))=(spinB u:ℂ):=by
  unfold spinB omega12;push_cast
  field_simp [A] <;>ring
 -- The identical coefficient after reading omega_12.
 change (Complex.I*(spinC p m u:ℂ)) • Z+
   (-(1/(2*(spinA u:ℂ))*(((omega12 u 1:ℝ):ℂ)/2))) • Y=_
 rw [E]
 abel
def ang(p m u:ℝ)(v d:V32):V32:=
 (spinA u:ℂ) • (Y*ᵥd)+(spinB u:ℂ) • (Y*ᵥv)+(Complex.I*(spinC p m u:ℂ)) • (Z*ᵥv)
def yuk(p:ℝ)(v:V32):V32:=(Complex.I*(p:ℂ)/2) • (H*ᵥv)
theorem actual_root_yukawa {N:ℕ}(b:Fin N→ℤ)(i j:Fin N){r:ℝ}(hr:0<r)(v:CMat N):
 (r:ℂ)*Complex.I*(AdS5CFT4.Gauge.bracket (Phi b r) v i j)=
 Complex.I*(p b i j:ℂ)/2*v i j:=by
 rw [phi_root]
 have nz:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
 field_simp [nz] <;>ring
#print axioms ch_sq
#print axioms ch_Y_anti
#print axioms H_ch_comm
#print axioms original_angle_matrix
#print axioms actual_root_yukawa
end AdS5CFT4.SUSY.IIBSpin.HooftSpin
