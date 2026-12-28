import AdS5CFT4.Protected.MultipletWardSymbol

/-! 22pp reduced-to-full Mellin Ward difference operator in the
actual 4d six-Gamma measure. The independent reduced pole input
is the next-next extremal three-factor seed. The full relative
residue polygons follow from Ward, not independent exchange
couplings; no common real transform strip is assumed. Source:
Rastelli–Zhou arXiv:1608.06624 equations (10), (13), (17)–(20),
(25), with p1=p2=2 and p3=p4=p. -/
noncomputable section
namespace AdS5CFT4.SUSY.MixedWardMellin
open AdS5CFT4.Protected.MultipletWard Real

def A {K:Type*}[Field K](s:K):K:=(4-s)/2
def B {K:Type*}[Field K](p s:K):K:=(2*p-s)/2
def C {K:Type*}[Field K](p t:K):K:=(p+2-t)/2
def D {K:Type*}[Field K](p s t:K):K:=(p+2-(4+2*p-s-t))/2
theorem physical_abcd {K:Type*}[Field K][CharZero K](p s t:K):
 A s+C p t+D p s t=2∧B p s=A s+p-2:=by
 unfold A B C D;constructor <;>ring

/-- The original unequal reduced measure: only the S pair
has different Gamma arguments. In the positive arguments
where the Gamma recursion is legitimate, all six shifts
are literal consequences of it. -/
theorem shifted_measure {a b c d:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)
 {i j:ℕ}(h:i+j≤2):
 Gamma (a+i)*Gamma (b+i)*Gamma (c+j)^2*Gamma (d+2-i-j)^2=
 (rise a i*rise b i*(rise c j)^2*(rise d (2-i-j))^2)*
   (Gamma a*Gamma b*Gamma c^2*Gamma d^2):=by
 have E:d+2-i-j=d+(↑(2-i-j:ℕ):ℝ):=by
  rw [Nat.cast_sub (by omega : j≤2-i),Nat.cast_sub (by omega : i≤2)];norm_num;ring
 rw [E,gamma_rise a ha,gamma_rise b hb,gamma_rise c hc,gamma_rise d hd]
 ring

def seed {K:Type*}[Field K](a c d:K):K:=1/((1-a)*(1-c)*(-1-d))
def shift {K:Type*}[Field K](a b c d:K)(i j:ℕ):K:=
 rise a i*rise b i*(rise c j)^2*(rise d (2-i-j))^2*seed (a+i) (c+j) (d-i-j)
def full {K:Type*}[Field K](a b c d S T:K):K:=
 six S T (shift a b c d 0 0) (shift a b c d 0 1) (shift a b c d 0 2)
   (shift a b c d 1 0) (shift a b c d 1 1) (shift a b c d 2 0)
def reduced {K:Type*}[Field K](a b c d S T:K):K:=
 six S T (-(d^2*(d+1))/((1-a)*(1-c))) (c*d/(1-a))
  (-(c^2*(c+1))/((1-a)*(1-d))) (b*d/(1-c)) (b*c/(1-d))
  (-(a*b*(b+1))/((1-c)*(1-d)))

/-- Six Ward shifts boil down to rational terms with at most two
different simple denominator factors. All generated spurious
intermediate poles at a,c,d and a+1,c+1,d+1 cancel. -/
theorem simplify {K:Type*}[Field K][CharZero K](a b c d S T:K)
 (ha:a≠0)(hc:c≠0)(hd:d≠0)(ha1:a+1≠0)(hc1:c+1≠0)(hd1:d+1≠0):
 full a b c d S T=reduced a b c d S T:=by
 unfold full shift seed reduced
 simp only [rise,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Nat.reduceSub,add_zero,sub_zero,one_mul,mul_one,one_pow]
 have x1:1-(a+1)= -a:=by ring
 have x2:1-(a+2)= -(a+1):=by ring
 have y1:1-(c+1)= -c:=by ring
 have y2:1-(c+2)= -(c+1):=by ring
 have z0: -1-d= -(d+1):=by ring
 have z10: -1-(d-1)= -d:=by ring
 have z20: -1-(d-2)=1-d:=by ring
 have z11: -1-(d-1-1)=1-d:=by ring
 simp only [x1,x2,y1,y2,z0,z10,z20,z11]
 congr 1
 all_goals
  simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  field_simp [ha,hc,hd,ha1,hc1,hd1] <;> ring

/-- Matching the conventional Mandelstam seed; rescaling the
original external normalization is separated. -/
theorem physical_seed {K:Type*}[Field K][CharZero K](p s t:K):
 seed (A s) (C p t) (D p s t)=8/((s-2)*(t-p)*(p-s-t)):=by
 unfold seed A C D
 have E:(1-(4-s)/2)*(1-(p+2-t)/2)*(-1-(p+2-(4+2*p-s-t))/2)=
   ((s-2)*(t-p)*(p-s-t))/8:=by ring
 rw [E];simp [div_eq_mul_inv,mul_inv_rev] <;> ring

#print axioms physical_abcd
#print axioms shifted_measure
#print axioms simplify
#print axioms physical_seed
end AdS5CFT4.SUSY.MixedWardMellin
