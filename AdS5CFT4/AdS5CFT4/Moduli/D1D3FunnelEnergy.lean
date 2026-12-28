import AdS5CFT4.Localization.RankJumpNahm
noncomputable section
open Matrix Real Set MeasureTheory
open scoped ComplexConjugate Interval
namespace AdS5CFT4.Moduli.D1D3Funnel
open AdS5CFT4.Localization.RankJumpNahm

def qform {k:ℕ}(A B C:M k):ℂ:=trace (A*A+B*B+C*C)
theorem actual_qform (k:ℕ)(c:ℂ):
    qform (c•X k) (c•Y k) (c•Z k)=c^2*((k:ℂ)^2-1)/4*k:=by
  unfold qform
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_add]
  rw [casimir]
  simp [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  <;> ring

theorem comm_phi {k:ℕ}{T U V:M k}(H:Localization.RankJumpNahm.comm U V=Complex.I•T)(s:ℝ):
    Localization.RankJumpNahm.comm (phi U s) (phi V s)=(((s:ℂ)⁻¹)^2*Complex.I)•T:=by
  unfold phi Localization.RankJumpNahm.comm
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_sub]
  rw [←Localization.RankJumpNahm.comm,H,smul_smul]
  congr 1;ring

theorem phiJet {k:ℕ}{T U V:M k}(H:Localization.RankJumpNahm.comm U V=Complex.I•T){s:ℝ}(hs:0<s):
    deriv (phi T) s=(-((s:ℂ)⁻¹)^2)•T:=by
  rw [(nahm H hs.ne').deriv,comm_phi H,smul_smul]
  congr 1
  calc _=(Complex.I^2)*((s:ℂ)⁻¹)^2:=by ring
    _=_:=by rw [Complex.I_sq];ring

def matrixEnergy(k:ℕ)(T lam s:ℝ):ℝ:=T*lam^2/2*((qform (deriv (phi (X k)) s) (deriv (phi (Y k)) s)
    (deriv (phi (Z k)) s)).re-(qform (Localization.RankJumpNahm.comm (phi (Y k) s) (phi (Z k) s))
    (Localization.RankJumpNahm.comm (phi (Z k) s) (phi (X k) s)) (Localization.RankJumpNahm.comm (phi (X k) s) (phi (Y k) s))).re)

theorem actual_matrix_energy(k:ℕ)(T lam:ℝ){s:ℝ}(hs:0<s):
    matrixEnergy k T lam s=T*lam^2*(k:ℝ)*((k:ℝ)^2-1)/(4*s^4):=by
  unfold matrixEnergy
  rw [phiJet YZ hs,phiJet ZX hs,phiJet XY hs,comm_phi YZ,comm_phi ZX,comm_phi XY,actual_qform,actual_qform]
  have H: (-((s:ℂ)⁻¹)^2)^2*((k:ℂ)^2-1)/4*k=
      ((((k:ℝ)^2-1)*(k:ℝ)/(4*s^4):ℝ):ℂ):=by
    push_cast;field_simp [Complex.ofReal_ne_zero.mpr hs.ne'] <;> ring
  have J: (((s:ℂ)⁻¹)^2*Complex.I)^2*((k:ℂ)^2-1)/4*k=
      ((-(((k:ℝ)^2-1)*(k:ℝ)/(4*s^4):ℝ):ℝ):ℂ):=by
    rw [mul_pow,Complex.I_sq];push_cast;field_simp [Complex.ofReal_ne_zero.mpr hs.ne'] <;> ring
  rw [H,J];simp only [Complex.ofReal_re];ring

def matrixRadiusSq(k:ℕ)(lam s:ℝ):ℝ:=lam^2/(k:ℝ)*(qform (phi (X k) s) (phi (Y k) s) (phi (Z k) s)).re

theorem actual_radius {k:ℕ}(hk:0<k)(lam:ℝ){s:ℝ}(hs:0<s):
    matrixRadiusSq k lam s=lam^2*((k:ℝ)^2-1)/(4*s^2):=by
  unfold matrixRadiusSq phi
  rw [actual_qform]
  have H:((s:ℂ)⁻¹)^2*((k:ℂ)^2-1)/4*k=((((k:ℝ)^2-1)*(k:ℝ)/(4*s^2):ℝ):ℂ):=by
    push_cast;field_simp [Complex.ofReal_ne_zero.mpr hs.ne'] <;> ring
  rw [H];simp only [Complex.ofReal_re]
  field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne',hs.ne'] <;> ring

def magMatrix(p b:ℝ):Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ:=Matrix.fromBlocks !![-1,0;0,1+p^2] 0 0 !![1,b;-b,1]
def d3Area(T Q r:ℝ):ℝ:=4*π*T*r^2*sqrt (-(magMatrix (Q/r^2) (Q/r^2)).det)
theorem actual_D3_density(T Q:ℝ){r:ℝ}(hr:0<r):d3Area T Q r=4*π*T*(r^2+Q^2/r^2):=by
  unfold d3Area magMatrix
  rw [det_fromBlocks_zero₂₁,det_fin_two_of,det_fin_two_of]
  have H: -(((-1:ℝ)*(1+(Q/r^2)^2)-0*0)*(1*1-(Q/r^2)*(-(Q/r^2))))=(1+(Q/r^2)^2)^2:=by ring
  rw [H,sqrt_sq (by positivity : 0≤1+(Q/r^2)^2)]
  field_simp [hr.ne'] <;> ring

def volDensity(T Q s:ℝ):ℝ:=4*π*T*(Q/s)^2*(-deriv (fun q:ℝ=>Q/q) s)
theorem actual_volume_density(T Q:ℝ){s:ℝ}(hs:0<s):volDensity T Q s=4*π*T*Q^3/s^4:=by
  unfold volDensity
  have J : HasDerivAt (fun q:ℝ=>Q/q) ((0*s-Q*1)/s^2) s := (hasDerivAt_const s Q).div (hasDerivAt_id s) hs.ne'
  rw [J.deriv]
  try simp only [id_eq]
  field_simp [hs.ne'] <;>ring

def d3Excess(k:ℕ)(T lam s:ℝ):ℝ:=d3Area (T/(2*π*lam)) (lam*(k:ℝ)/2) (lam*(k:ℝ)/(2*s)) *
    (-deriv (fun q:ℝ=>lam*(k:ℝ)/2/q) s)-T*k

theorem actual_D3_excess {k:ℕ}(hk:0<k)(T:ℝ){lam s:ℝ}(hl:0<lam)(hs:0<s):
    d3Excess k T lam s=T*lam^2*(k:ℝ)^3/(4*s^4):=by
  unfold d3Excess
  have J : HasDerivAt (fun q:ℝ=>lam*(k:ℝ)/2/q) ((0*s-(lam*(k:ℝ)/2)*1)/s^2) s := (hasDerivAt_const s (lam*(k:ℝ)/2)).div (hasDerivAt_id s) hs.ne'
  rw [actual_D3_density _ _ (by positivity),J.deriv]
  try simp only [id_eq]
  field_simp [hl.ne',hs.ne',pi_ne_zero,show (k:ℝ)≠0 by exact_mod_cast hk.ne'] <;>ring

theorem actual_same_sigma {k:ℕ}(hk:0<k)(T:ℝ){lam s:ℝ}(hl:0<lam)(hs:0<s):
    matrixEnergy k T lam s=(1-1/(k:ℝ)^2)*d3Excess k T lam s:=by
  rw [actual_matrix_energy _ _ _ hs,actual_D3_excess hk T hl hs]
  field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne',hs.ne'] <;>ring

theorem actual_same_radius {k:ℕ}(hk:1<k)(T:ℝ){lam s:ℝ}(hl:0<lam)(hs:0<s):
    matrixEnergy k T lam s=(k:ℝ)/sqrt ((k:ℝ)^2-1)*volDensity (T/(2*π*lam)) (lam*sqrt ((k:ℝ)^2-1)/2) s:=by
  have K:(1:ℝ)<k:=by exact_mod_cast hk
  have p:0<(k:ℝ)^2-1:=by nlinarith
  rw [actual_matrix_energy _ _ _ hs,actual_volume_density _ _ hs]
  have C : (sqrt ((k:ℝ)^2-1))^3 = sqrt ((k:ℝ)^2-1)*((k:ℝ)^2-1) := by rw [pow_succ, sq_sqrt p.le]; ring
  rw [show (lam*sqrt ((k:ℝ)^2-1)/2)^3 = lam^3*sqrt ((k:ℝ)^2-1)*((k:ℝ)^2-1)/8 by rw [div_pow,mul_pow,C]; norm_num; ring]
  field_simp [hl.ne',hs.ne',pi_ne_zero,(sqrt_pos.mpr p).ne'] <;> ring
#print axioms actual_matrix_energy
#print axioms actual_radius
#print axioms actual_D3_density
#print axioms actual_volume_density
#print axioms actual_same_sigma
#print axioms actual_same_radius
end AdS5CFT4.Moduli.D1D3Funnel
