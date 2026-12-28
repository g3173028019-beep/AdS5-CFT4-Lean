import AdS5CFT4.SUSY.MarginalSpinGauss
/-! Exact nonnegative spin-zero coefficient of the *unequal*
Dolan–Osborn radial block. Two shifted hypergeometric
products from angular frequency ±1 cancel to a manifest
positive rational factor, even if the upper series terminates. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open MarginalDescendant

structure Packet where
 external:ℝ
 dim:ℝ
 spin:ℕ
 unitarity:(spin:ℝ)+2<dim

def h(d:Packet):ℝ:=(d.dim+d.spin)/2
def g(d:Packet):ℝ:=(d.dim-d.spin-2)/2
def shiftParam(d:Packet):ℝ:=(4-d.external)/2
lemma h_pos(d:Packet):0<h d:=by unfold h;linarith [d.unitarity,Nat.cast_nonneg (α:=ℝ) d.spin]
lemma g_pos(d:Packet):0<g d:=by unfold g;linarith [d.unitarity]
lemma dim_gap(d:Packet):2<d.dim:=by linarith [d.unitarity,Nat.cast_nonneg (α:=ℝ) d.spin]
lemma hg_relation(d:Packet):h d=g d+d.spin+1:=by unfold h g;ring

def A(d:Packet):ℕ→ℝ:=coeff (h d) (shiftParam d)
def B(d:Packet):ℕ→ℝ:=coeff (g d) (shiftParam d)
def direct(d:Packet)(n:ℕ):ℝ:=A d n*B d (n+d.spin)
def subtract(d:Packet):ℕ→ℝ
 | 0=>0
 | n+1=>A d n*B d (n+d.spin+2)
def scalarCoeff(d:Packet)(n:ℕ):ℝ:=direct d n-subtract d n

def positiveFactor(d:Packet)(n:ℕ):ℝ:=
 ((d.spin:ℝ)+1)*(d.dim-2)/(((n:ℝ)+d.spin+1)*(d.dim+n-2))

theorem actual_scalar_coeff_positive_factor(d:Packet)(n:ℕ):
 scalarCoeff d n=positiveFactor d n*direct d n:=by
 cases n with
 | zero=>
   unfold scalarCoeff subtract positiveFactor
   push_cast
   rw [sub_zero,zero_add,add_zero,div_self (mul_ne_zero (by positivity) (sub_ne_zero.mpr (dim_gap d).ne')),one_mul]
 | succ n=>
   let L:ℝ:=((n:ℝ)+1)*(2*h d+n)
   let R:ℝ:=((n:ℝ)+d.spin+2)*(2*g d+n+d.spin+1)
   let C:ℝ:=(h d+shiftParam d+n)^2*A d n*B d (n+d.spin+1)
   have Lpos:0<L:=by unfold L;positivity [h_pos d]
   have Rpos:0<R:=by unfold R;positivity [g_pos d]
   have D1:direct d (n+1)=C/L:=by
     unfold direct C A B L
     rw [show n+1+d.spin=n+d.spin+1 by omega,coeff_step (h_pos d) _ n]
     ring
   have D2:subtract d (n+1)=C/R:=by
     change A d n*B d (n+d.spin+2)=_
     unfold C R A B
     rw [show n+d.spin+2=(n+d.spin+1)+1 by omega,coeff_step (g_pos d) _ (n+d.spin+1)]
     push_cast
     rw [show g d+shiftParam d+((n:ℝ)+d.spin+1)=h d+shiftParam d+n by rw [hg_relation];ring,
       show (n:ℝ)+d.spin+1+1=(n:ℝ)+d.spin+2 by ring,
       show 2*g d+((n:ℝ)+d.spin+1)=2*g d+n+d.spin+1 by ring]
     ring
   have J:R-L=((d.spin:ℝ)+1)*(d.dim-2):=by unfold R L h g;ring
   have K:R=((n:ℝ)+1+d.spin+1)*(d.dim+((n:ℝ)+1)-2):=by unfold R g;ring
   have F:positiveFactor d (n+1)=(R-L)/R:=by
     unfold positiveFactor
     push_cast
     rw [←J,←K]
   unfold scalarCoeff
   rw [D1,D2,F]
   have finalIdentity(c l r:ℝ)(hl:l≠0)(hr:r≠0):c/l-c/r=(r-l)/r*(c/l):=by
     field_simp [hl,hr] <;>ring
   exact finalIdentity C L R Lpos.ne' Rpos.ne'
lemma scalarCoeff_nonneg(d:Packet)(n:ℕ):0≤scalarCoeff d n:=by
 rw [actual_scalar_coeff_positive_factor]
 unfold positiveFactor direct A B
 have D:0<d.dim+(n:ℝ)-2:=by linarith [dim_gap d,Nat.cast_nonneg (α:=ℝ) n]
 positivity [dim_gap d,coeff_nonneg (h_pos d) (shiftParam d) n,coeff_nonneg (g_pos d) (shiftParam d) (n+d.spin)]
lemma scalarCoeff_le_direct(d:Packet)(n:ℕ):scalarCoeff d n≤direct d n:=by
 unfold scalarCoeff
 have H:0≤subtract d n:=by
   cases n with
   | zero=>simp [subtract]
   | succ n=>exact mul_nonneg (coeff_nonneg (h_pos d) _ _) (coeff_nonneg (g_pos d) _ _)
 linarith
lemma actual_scalar_coeff_ground(d:Packet):scalarCoeff d 0=B d d.spin:=by
 simp [scalarCoeff,direct,subtract,A,coeff_zero]
#print axioms actual_scalar_coeff_positive_factor
#print axioms scalarCoeff_nonneg
end AdS5CFT4.SUSY.MarginalSpin
