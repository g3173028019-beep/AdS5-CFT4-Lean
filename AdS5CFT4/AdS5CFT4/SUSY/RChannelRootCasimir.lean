import AdS5CFT4.SUSY.RChannelDeterminant

/-! True polynomial differential operators in the physical
internal roots α,β. The d=6 conjugation by α−β is verified
by derivation and product rule, so no rational pole is used
at equal roots. Source Nirschl–Osborn (B.17),(B.20)–(B.22). -/
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.RChannel

def da(f:P):P:=Bivariate.swap (derivative (Bivariate.swap f))
def db(f:P):P:=derivative f
lemma da_add(f g:P):da (f+g)=da f+da g:=by simp [da,derivative_add]
lemma da_sub(f g:P):da (f-g)=da f-da g:=by simp [da,derivative_sub]
lemma da_mul(f g:P):da (f*g)=da f*g+f*da g:=by
 unfold da
 simp only [map_mul,derivative_mul,map_add,Bivariate.swap_swap_apply]
lemma da_inner(p:ℂ[X]):da (C p)=C (derivative p):=by
 rw [da,Bivariate.swap_C,derivative_map,Bivariate.swap_map_C]
lemma da_outer(p:ℂ[X]):da (p.map C)=0:=by
 rw [da,Bivariate.swap_map_C,derivative_C,map_zero]
lemma db_inner(p:ℂ[X]):db (C p)=0:=derivative_C
lemma db_outer(p:ℂ[X]):db (p.map C)=(derivative p).map C:=derivative_map p C
lemma da_ax:da ax=1:=by simp [ax,da_inner]
lemma da_bx:da bx=0:=by simp [bx,da,Bivariate.swap_Y,derivative_C]
lemma db_ax:db ax=0:=by simp [ax,db]
lemma db_bx:db bx=1:=by simp [bx,db]
lemma da_diff:da diff=1:=by simp [diff,da_sub,da_ax,da_bx]
lemma db_diff:db diff= -1:=by simp [diff,db,ax,bx,derivative_sub]
lemma da_one:da (1:P)=0:=by simp [da]
lemma da_zero:da (0:P)=0:=by simp [da]
lemma da_neg(f:P):da (-f)= -da f:=by simp [da,derivative_neg]
lemma db_add(f g:P):db (f+g)=db f+db g:=derivative_add
lemma db_sub(f g:P):db (f-g)=db f-db g:=derivative_sub
lemma db_mul(f g:P):db (f*g)=db f*g+f*db g:=derivative_mul
lemma db_one:db (1:P)=0:=by simp [db]
lemma db_zero:db (0:P)=0:=by simp [db]
lemma db_neg(f:P):db (-f)= -db f:=derivative_neg f

def wa:P:=ax*(1-ax)
def wb:P:=bx*(1-bx)
lemma da_wa:da wa=1-2*ax:=by
 simp [wa,da_mul,da_sub,da_ax,da_one];ring
lemma db_wb:db wb=1-2*bx:=by
 simp [wb,db_mul,db_sub,db_bx,db_one];ring
lemma wa_inner:wa=C (X-X^2):=by simp [wa,ax,pow_two,mul_sub]
lemma wb_outer:wb=(X-X^2:ℂ[X]).map C:=by simp [wb,bx,pow_two,mul_sub]

def D4(f:P):P:=da (wa*da f)+db (wb*db f)
def weightedD6(f:P):P:=diff*D4 f+2*(wa*da f-wb*db f)
lemma D4_sub(f g:P):D4 (f-g)=D4 f-D4 g:=by
 unfold D4
 simp only [da_sub,db_sub,mul_sub]
 ring
lemma D4_separated(p q:ℂ[X]):D4 (C p*q.map C)=
 C (legOp p)*q.map C+C p*(legOp q).map C:=by
 unfold D4
 have A0:da (C p*q.map C)=C (derivative p)*q.map C:=by rw [da_mul,da_inner,da_outer,mul_zero,add_zero]
 have B0:db (C p*q.map C)=C p*(derivative q).map C:=by rw [db_mul,db_inner,db_outer,zero_mul,zero_add]
 rw [A0,B0,wa_inner,wb_outer]
 have A:C (X-X^2)*(C (derivative p)*q.map C)=C ((X-X^2)*derivative p)*q.map C:=by
  rw [←mul_assoc,C_mul]
 have B:((X-X^2:ℂ[X]).map C)*(C p*(derivative q).map C)=C p*(((X-X^2)*derivative q).map C):=by
  rw [Polynomial.map_mul];ring
 rw [A,B,da_mul,db_mul,da_inner,da_outer,db_inner,db_outer,mul_zero,zero_mul,add_zero,zero_add]
 rfl

theorem determinant_eigen(n m:ℕ):D4 (det n m)=
 CC (-(((n:ℂ)+1)*(n+2)+(m:ℂ)*(m+1)))*det n m:=by
 unfold det
 rw [D4_sub,D4_separated,D4_separated]
 have A(k:ℕ):C (legOp (leg k))=CC (-(k:ℂ)*(k+1))*C (leg k):=by
  rw [leg_eigen,C_mul]
 have B(k:ℕ):(legOp (leg k)).map C=CC (-(k:ℂ)*(k+1))*(leg k).map C:=by
  rw [leg_eigen,Polynomial.map_mul,Polynomial.map_C]
 rw [A,A,B,B]
 calc
  _=(CC (-((n+1:ℕ):ℂ)*(((n+1:ℕ):ℂ)+1))+CC (-(m:ℂ)*(m+1)))*
   (C (leg (n+1))*(leg m).map C-C (leg m)*(leg (n+1)).map C):=by ring
  _=_:=by
   rw [←map_add,←map_add]
   congr 1
   push_cast
   ring

/-- Exact polynomial conjugation (α−β) D6 f = D4[(α−β)f]+
2(α−β)f. This includes the coincident-root limit as a polynomial
identity, not a pointwise singular-coordinate assertion. -/
theorem conjugation(f:P):weightedD6 f=D4 (diff*f)+2*diff*f:=by
 unfold weightedD6 D4
 simp only [da_mul,db_mul,da_diff,db_diff,one_mul,neg_one_mul,da_add,db_add,da_neg,db_neg,
  da_wa,db_wb,db_one,mul_zero,zero_mul]
 unfold diff
 ring

theorem physical_eigen(n m:ℕ):weightedD6 (harmonic n m)=
 CC (-((n:ℂ)*(n+3)+(m:ℂ)*(m+1)))*diff*harmonic n m:=by
 rw [conjugation,←fact,determinant_eigen]
 have H:2*diff*harmonic n m=(2:P)*det n m:=by rw [fact];ring
 rw [H,←add_mul]
 have E:(2:P)=CC (2:ℂ):=by change (2:P)=C (C (2:ℂ));rw [C_ofNat,C_ofNat]
 rw [E,←map_add,←map_add]
 have F:(-(((n:ℂ)+1)*(n+2)+(m:ℂ)*(m+1)))+2=
  -((n:ℂ)*(n+3)+(m:ℂ)*(m+1)):=by ring
 rw [F,fact]
 ring

#print axioms D4_separated
#print axioms conjugation
#print axioms physical_eigen
end AdS5CFT4.SUSY.RChannel
