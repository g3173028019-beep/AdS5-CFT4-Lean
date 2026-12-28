import AdS5CFT4.Perturbative.S4MirrorDynRemainder
/-! Exact symbolic certificates in the actual four-dimensional Baxter quotient.
Every multiplication/inversion is kernel-verified on cubic coefficient
vectors. Expanded coefficients are exact rational Gaussian polynomial
certificates obtained by polynomial Euclidean reduction, not fitted roots.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
def dynD(q:ℂ):R4:=⟨(-2*q+-1),((4*I)*q+(4*I)),(4),0⟩
def dynC(q:ℂ):R4:=⟨((-35/36)*q^3+(-35/18)*q^2+(-335/72)*q+(-265/72)),(((35/18)*I)*q^3+((70/9)*I)*q^2+((545/36)*I)*q+((335/36)*I)),((70/9)*q^2+(35/2)*q+(175/18)),(((-35/3)*I)*q+((-35/3)*I))⟩
def dynL(q:ℂ):R4:=⟨((45/8)),(((-205/12)*I)),((-35/2)),(((35/3)*I))⟩
def dynM(q:ℂ):R4:=⟨((35/12)*q^4+(65/24)*q^2),(((-35/3)*I)*q^3+((-65/12)*I)*q),((-35/2)*q^2),(((35/3)*I)*q)⟩
def dynR(q:ℂ):R4:=⟨((35/12)*q^4+(35/3)*q^3+(485/24)*q^2+(205/12)*q+(45/8)),(((-35/3)*I)*q^3+(-35*I)*q^2+((-485/12)*I)*q+((-205/12)*I)),((-35/2)*q^2+-35*q+(-35/2)),(((35/3)*I)*q+((35/3)*I))⟩
def dynDinv(q:ℂ):R4:=⟨((-55/128)*q^3+(-39/64)*q^2+(-599/896)*q+(-87/448)),(((-55/64)*I)*q^3+((-55/32)*I)*q^2+((-823/448)*I)*q+((-219/224)*I)),((35/96)*q^3+(35/48)*q^2+(85/96)*q+(13/48)),(((35/48)*I)*q^3+((35/24)*I)*q^2+((85/48)*I)*q+((25/24)*I))⟩
def dynDden(q:ℂ):ℂ:=(1*q^4+2*q^3+(17/7)*q^2+(10/7)*q+(12/35))
theorem dynD_inverse(q:ℂ):(dynD q).mul (dynDinv q)=R4.const (dynDden q):=by
  ext <;> simp only [R4.mul,R4.const,dynD,dynDinv,dynDden] <;> ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring
def dynLinv(q:ℂ):R4:=⟨((9/64)),(((137/288)*I)),((-35/144)),(((-35/72)*I))⟩
def dynLden(q:ℂ):ℂ:=(1)
theorem dynL_inverse(q:ℂ):(dynL q).mul (dynLinv q)=R4.const (dynLden q):=by
  ext <;> simp only [R4.mul,R4.const,dynL,dynLinv,dynLden] <;> ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring
def dynMinv(q:ℂ):R4:=⟨((12/35)*q^5+(78/49)*q^3+(6738/8575)*q),(((48/35)*I)*q^4+((1404/245)*I)*q^2+((18012/8575)*I)),((-24/7)*q^3+(-312/245)*q),(((-48/7)*I)*q^2+((-624/245)*I))⟩
def dynMden(q:ℂ):ℂ:=(1*q^9+(39/7)*q^7+(2043/245)*q^5+(6721/1715)*q^3+(4428/8575)*q)
theorem dynM_inverse(q:ℂ):(dynM q).mul (dynMinv q)=R4.const (dynMden q):=by
  ext <;> simp only [R4.mul,R4.const,dynM,dynMinv,dynMden] <;> ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring
def dynRinv(q:ℂ):R4:=⟨((12/35)*q^5+(12/7)*q^4+(246/49)*q^3+(402/49)*q^2+(62388/8575)*q+(23328/8575)),(((48/35)*I)*q^4+((192/35)*I)*q^3+((684/49)*I)*q^2+((4152/245)*I)*q+((78912/8575)*I)),((-24/7)*q^3+(-72/7)*q^2+(-2832/245)*q+(-1152/245)),(((-48/7)*I)*q^2+((-96/7)*I)*q+((-2304/245)*I))⟩
def dynRden(q:ℂ):ℂ:=(1*q^9+9*q^8+(291/7)*q^7+123*q^6+(61578/245)*q^5+(17772/49)*q^4+(628216/1715)*q^3+(425568/1715)*q^2+(874368/8575)*q+(165888/8575))
theorem dynR_inverse(q:ℂ):(dynR q).mul (dynRinv q)=R4.const (dynRden q):=by
  ext <;> simp only [R4.mul,R4.const,dynR,dynRinv,dynRden] <;> ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.dynR_inverse
