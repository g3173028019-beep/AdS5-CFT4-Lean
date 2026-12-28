import AdS5CFT4.Protected.HopfDualRR

/-! Real internal orthonormal five-frame of the Hopf-dual
CP²×S¹, orientation (e₀,e₁,e₂,e₃,e₄=circle). The genuine
NS form has H=(2/L)(e₀∧e₁+e₂∧e₃)∧e₄. Its slot signs are
read from the actual B derivative at the affine origin and
transported to any orthonormal Kähler frame (adapted frame
input). RR Page four-form is the oriented base volume.
Compute every finite component contraction, not just the trace. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real Finset
open scoped BigOperators
abbrev F:=Fin 5

def δ(i j:F):ℤ:=if i=j then 1 else 0
def omegaSign(i j:F):ℤ:=δ i 0*δ j 1-δ i 1*δ j 0+δ i 2*δ j 3-δ i 3*δ j 2
def Hsign(i j k:F):ℤ:=omegaSign i j*δ k 4+omegaSign j k*δ i 4+omegaSign k i*δ j 4
def cmpSign(i j:F):ℤ:=if i=j then 0 else if i<j then 1 else -1
def Fsign(i j k l:F):ℤ:=if i=4∨j=4∨k=4∨l=4 then 0 else
    cmpSign i j*cmpSign i k*cmpSign i l*cmpSign j k*cmpSign j l*cmpSign k l

def Hbare(i j:F):ℤ:=∑m:F,∑n:F,Hsign i m n*Hsign j m n
def Fbare(i j:F):ℤ:=∑m:F,∑n:F,∑p:F,Fsign i m n p*Fsign j m n p
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem actual_Hbare(i j:F):Hbare i j=if i=j then (if i=4 then 4 else 2) else 0:=by
  fin_cases i <;>fin_cases j <;> decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem actual_Fbare(i j:F):Fbare i j=if i=j ∧ i≠4 then 6 else 0:=by
  fin_cases i <;>fin_cases j <;> decide

def Hcomp(a:ℝ)(i j k:F):ℝ:=a*Hsign i j k
def Fcomp(b:ℝ)(i j k l:F):ℝ:=b*Fsign i j k l
def Hcontract(a:ℝ)(i j:F):ℝ:=∑m:F,∑n:F,Hcomp a i m n*Hcomp a j m n
def Fcontract(b:ℝ)(i j:F):ℝ:=∑m:F,∑n:F,∑p:F,Fcomp b i m n p*Fcomp b j m n p
lemma Hfactor(a:ℝ)(i j:F):Hcontract a i j=a^2*(Hbare i j:ℝ):=by
  unfold Hcontract Hbare
  push_cast
  simp only [Finset.mul_sum,Hcomp]
  apply sum_congr rfl;intro m _;apply sum_congr rfl;intro n _;ring
lemma Ffactor(b:ℝ)(i j:F):Fcontract b i j=b^2*(Fbare i j:ℝ):=by
  unfold Fcontract Fbare
  push_cast
  simp only [Finset.mul_sum,Fcomp]
  apply sum_congr rfl;intro m _;apply sum_congr rfl;intro n _;apply sum_congr rfl;intro p _;ring

theorem Hcomponents(a:ℝ)(i j:F):Hcontract a i j=if i=j then (if i=4 then 4*a^2 else 2*a^2) else 0:=by
  rw [Hfactor,actual_Hbare]
  split_ifs <;> push_cast <;>ring
theorem Fcomponents(b:ℝ)(i j:F):Fcontract b i j=if i=j ∧ i≠4 then 6*b^2 else 0:=by
  rw [Ffactor,actual_Fbare]
  split_ifs <;> push_cast <;>ring

def baseVector(i:F):U:=![basisU 0,basisU 1,basisU 2,basisU 3,0] i
lemma omega_read(i j:F):d4 (J4 (baseVector i)) (baseVector j)=(omegaSign i j:ℝ):=by
  fin_cases i <;>fin_cases j <;>norm_num [baseVector,basisU,d4,J4,omegaSign,δ,Fin.sum_univ_succ]
lemma d4_scale(a b:ℝ)(u v:U):d4 (a • u) (b • v)=a*b*d4 u v:=by
  unfold d4;simp [Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ];ring
lemma J4_scale(a:ℝ)(u:U):J4 (a • u)=a • J4 u:=by ext i;fin_cases i <;>simp [J4,Pi.smul_apply,smul_eq_mul]
lemma origin_curvature(v z:U):curvature 0 v z=2*d4 (J4 v) z:=by
  rw [actual_Kahler];simp [fs,S,d4,J4,Fin.sum_univ_succ]
lemma curvature_frame(L:ℝ)(hL:0<L)(i j:F):curvature 0 (L⁻¹ • baseVector i) (L⁻¹ • baseVector j)=2/L^2*(omegaSign i j:ℝ):=by
  rw [origin_curvature,J4_scale,d4_scale,omega_read]
  field_simp [hL.ne'] <;> ring

def circleVector(L α:ℝ)(i:F):ℝ:=L/α*(δ i 4:ℝ)
theorem actual_H_frame(L α:ℝ)(hL:0<L)(hα:0<α)(i j k:F):
    dualH α 0 (L⁻¹ • baseVector i) (L⁻¹ • baseVector j) (L⁻¹ • baseVector k)
      (circleVector L α i) (circleVector L α j) (circleVector L α k)=Hcomp (2/L) i j k:=by
  unfold dualH Hcomp Hsign circleVector
  rw [curvature_frame L hL i j,curvature_frame L hL j k,curvature_frame L hL k i]
  push_cast
  field_simp [hL.ne',hα.ne'] <;> ring

theorem actual_dressed_Four(gs L α:ℝ)(hg:0<gs)(hL:0<L)(hα:0<α):
    dualCoupling gs L α*(4*L^4/(gs*sqrt α)/L^4)=4/L:=by
  unfold dualCoupling
  field_simp [hg.ne',hL.ne',(sqrt_pos.mpr hα).ne']
#print axioms actual_Hbare
#print axioms actual_Fbare
#print axioms actual_H_frame
#print axioms actual_dressed_Four
end AdS5CFT4.Protected.HopfT
