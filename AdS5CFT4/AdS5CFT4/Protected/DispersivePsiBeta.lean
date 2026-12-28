import AdS5CFT4.Protected.DispersivePsiTail

/-! Damping coefficient from the finite recurrence and its harmonic sum. See arXiv:2207.01615. -/
noncomputable section
namespace AdS5CFT4.Protected.DispersivePsi
open Finset

def S (n:ℕ):ℝ:=∑ i∈range n,1/((i:ℝ)+1)^2
lemma Ssucc (n:ℕ):S (n+1)=S n+1/((n:ℝ)+1)^2:=by unfold S;rw [sum_range_succ]
def a (r:ℕ):ℝ:=1/(2*(r:ℝ)+1)
def b (r:ℕ):ℝ:=1/(2*(r:ℝ)+2)
def c (r:ℕ):ℝ:=1/(2*(r:ℝ)+3)
def d (r:ℕ):ℝ:=1/(2*(r:ℝ)-1)
def p (r:ℕ):ℝ:=1/(4*(r:ℝ)+1)
def q0 (r:ℕ):ℝ:=1/(4*(r:ℝ)+3)
def s (r:ℕ):ℝ:=1/(4*(r:ℝ)+5)
def rat (r:ℕ):ℝ:=p r-a r+d r
def diag (r:ℕ):ℝ:=2*H (4*r)-3*H (2*r)+rat r
def finite (r:ℕ):ℝ:=∑ n∈range (r-1),H (2*(n+1))*(1/(2*(n:ℝ)+1)+1/(2*n+4))
def target (r:ℕ):ℝ:=H (2*r)*(2*H (2*r)-H (4*r)-rat r)+S (2*r)/2

def beta (r:ℕ):ℝ:=H (4*r)-H (2*r)+S (2*r)/(2*H (2*r))
lemma source_rational (r:ℕ)(hr:1≤r):rat r=((2*(r:ℝ))^2+4*(2*r)+1)/((2*r-1)*(2*r+1)*(4*r+1)):=by
 have hr':(1:ℝ)≤r:=by exact_mod_cast hr
 unfold rat p a d
 field_simp (disch:=first | positivity | linarith) <;>ring
lemma actual_finite_step (r:ℕ)(hr:1≤r):finite (r+1)=finite r+H (2*r)*(d r+b r):=by
 let g:ℕ→ℝ:=fun n=>H (2*(n+1))*(1/(2*(n:ℝ)+1)+1/(2*n+4))
 change (∑ n∈range (r+1-1),g n)=(∑ n∈range (r-1),g n)+H (2*r)*(d r+b r)
 have A:=sum_range_succ g (r-1)
 rw [show r-1+1=r by omega] at A
 rw [show r+1-1=r by omega,A]
 unfold g d b
 rw [show r-1+1=r by omega,Nat.cast_sub hr]
 push_cast;ring_nf
lemma twoH (r:ℕ):H (2*(r+1))=H (2*r)+a r+b r:=by
 rw [show 2*(r+1)=(2*r+1)+1 by omega,Hsucc (2*r+1),Hsucc (2*r)]
 unfold a b;push_cast;ring_nf
lemma fourH (r:ℕ):H (4*(r+1))=H (4*r)+p r+a r/2+q0 r+b r/2:=by
 rw [show 4*(r+1)=(((4*r+1)+1)+1)+1 by omega,Hsucc ((4*r+1)+1+1),Hsucc (4*r+1+1),Hsucc (4*r+1),Hsucc (4*r)]
 unfold p a q0 b;push_cast;ring_nf
 field_simp (disch:=positivity)<;>ring
lemma twoS (r:ℕ):S (2*(r+1))=S (2*r)+(a r)^2+(b r)^2:=by
 rw [show 2*(r+1)=(2*r+1)+1 by omega,Ssucc (2*r+1),Ssucc (2*r)]
 unfold a b;push_cast;ring_nf
 field_simp (disch:=positivity)<;>ring
lemma rnext (r:ℕ):rat (r+1)=s r-c r+a r:=by
 unfold rat p a d s c;push_cast;ring_nf
lemma f_read (r:ℕ):f r 0=H (2*r)+a r+b r:=by
 rw [←twoH];unfold f;congr 1 <;> omega
lemma k_read (r:ℕ):K r=3*(H (2*r)+a r)/2+b r-(H (4*r)+p r+a r/2+q0 r):=by
 unfold K
 rw [Hsucc (2*r),show 4*r+3=((4*r+1)+1)+1 by omega,Hsucc (4*r+1+1),Hsucc (4*r+1),Hsucc (4*r)]
 unfold a b p q0;push_cast;ring_nf
 field_simp (disch:=positivity)<;>ring
lemma reciprocal_product (r:ℕ):(a r+b r)*q0 r=a r*b r:=by
 unfold a b q0
 field_simp (disch:=positivity) <;>ring
lemma recurrence_algebra (h g z A B C D P Q R:ℝ)(E:(A+B)*Q=A*B):
 (h+A+B)*(2*(h+A+B)-(g+P+A/2+Q+B/2)-(R-C+A))+(z+A^2+B^2)/2-
 (h*(2*h-g-(P-A+D))+z/2)=
 h*(D+B)+(h+A+B)*(B+C-Q-R)+(A+B)*(3*(h+A)/2+B-(g+P+A/2+Q)):=by
 linear_combination E
lemma actual_target_step (r:ℕ):target (r+1)-target r=H (2*r)*(d r+b r)+f r 0*w r+u r*K r:=by
 unfold target
 rw [twoH,fourH,twoS,rnext,f_read,k_read]
 change _=H (2*r)*(d r+b r)+(H (2*r)+a r+b r)*(b r+c r-q0 r-s r)+(a r+b r)*(3*(H (2*r)+a r)/2+b r-(H (4*r)+p r+a r/2+q0 r))
 unfold rat
 exact recurrence_algebra (H (2*r)) (H (4*r)) (S (2*r)) (a r) (b r) (c r) (d r) (p r) (q0 r) (s r) (reciprocal_product r)

theorem exact_harmonic_tail (r:ℕ)(hr:1≤r):finite r+val r=target r:=by
 induction r with
 | zero=>omega
 | succ r IH=>
   by_cases h0:r=0
   · subst r
     norm_num [finite,val,target,f,w,u,K,H,S,rat,p,a,d,sum_range_succ]
   · have R:1≤r:=by omega
     rw [actual_finite_step r R,val]
     linarith only [IH R,actual_target_step r]
lemma Hpos (r:ℕ)(hr:1≤r):0<H (2*r):=by
 obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (show 2*r≠0 by omega)
 rw [hn,Hsucc]
 exact add_pos_of_nonneg_of_pos (Hnonneg n) (by positivity)

theorem actual_beta_identity (r:ℕ)(hr:1≤r):beta r*H (2*r)=diag r*H (2*r)+finite r+val r:=by
 have E:finite r+val r=target r:=exact_harmonic_tail r hr
 rw [show diag r*H (2*r)+finite r+val r=diag r*H (2*r)+target r by linarith only [E]]
 unfold beta diag target
 field_simp [(Hpos r hr).ne'] <;>ring

theorem actual_corrected_B33 (r:ℕ)(hr:1≤r):HasSum (fun n:ℕ=>f r n*row r n)
 (beta r*H (2*r)-diag r*H (2*r)-finite r):=by
 have E:beta r*H (2*r)-diag r*H (2*r)-finite r=val r:=by linarith only [actual_beta_identity r hr]
 rw [E];exact actual_tail r

 
theorem harmonic_factor_identity:
 beta 1=1 ∧ diag 1=8/15 ∧ val 1=7/10 ∧
 beta 1*H 2≠diag 1+finite 1+val 1:=by
 norm_num [beta,diag,val,finite,H,S,f,w,u,K,rat,p,a,d,sum_range_succ]
#print axioms actual_target_step
#print axioms actual_beta_identity
#print axioms actual_corrected_B33
#print axioms harmonic_factor_identity
end AdS5CFT4.Protected.DispersivePsi
