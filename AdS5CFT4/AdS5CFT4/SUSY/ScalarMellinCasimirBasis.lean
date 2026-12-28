import AdS5CFT4.SUSY.AllTwistStringUnitarity

/-! # All scalar CFT/Mellin basis rows share the actual quadratic Casimir
4d scalar waves have eigenvalue 2(n+2)(n+4). In the Mellin frame the
operator combines s and s−2. Its Newton tower is generated from the
constant amplitude, and the analytically normalized spectral density
evolves by exactly the same three-term relation, including n<q. -/
noncomputable section
namespace AdS5CFT4.SUSY.StringTowers

def fall (x:ℝ):ℕ→ℝ | 0=>1 | q+1=>(x-q)*fall x q
def node (q:ℕ):ℝ:=q*((q:ℝ)+6)
def spec (n:ℕ):ℝ:=n*((n:ℝ)+6)
def norm₀ (n:ℕ):ℝ:=k5 n^2*(n+3)/(120*(2*(n:ℝ)+5)*(2*n+7))
def relative (n:ℕ):ℕ→ℝ | 0=>1 | q+1=>(spec n-node q)/(q+6:ℝ)*relative n q
def rho (n q:ℕ):=norm₀ n*relative n q
def M (q:ℕ)(s:ℝ):= -4*fall (s/2-2) q
def cas (f:ℝ→ℝ)(s:ℝ):=(s*(s+4)*f s-(s-4)^2*f (s-2))/2
def eig (n:ℕ):ℝ:=(n+3:ℝ)*(n+4)+(n+1:ℝ)*(n+4)

theorem shift (q:ℕ)(x:ℝ):x*fall (x-1) q=(x-q)*fall x q:=by
  induction q with
  | zero=>simp [fall]
  | succ q ih=>simp only [fall,Nat.cast_succ];linear_combination (x-1-q)*ih

theorem mellin (q:ℕ)(s:ℝ):cas (M q) s=2*(q+6:ℝ)*M (q+1) s+2*(node q+8)*M q s:=by
  have H:=shift q (s/2-2)
  unfold cas M node;simp only [fall]
  rw [show (s-2)/2-2=s/2-2-1 by ring]
  linear_combination (8*(s/2-2))*H

theorem spectral (n q:ℕ):eig n*rho n q=2*(q+6:ℝ)*rho n (q+1)+2*(node q+8)*rho n q:=by
  unfold rho;simp only [relative];unfold eig node spec;field_simp;ring

/-- Uniqueness of the scalar intertwiner with its physical seed. -/
theorem only_tower (n:ℕ)(p:ℕ→ℝ)(p0:p 0=norm₀ n)
    (rec:∀q,eig n*p q=2*(q+6:ℝ)*p (q+1)+2*(node q+8)*p q):
    ∀q,p q=rho n q:=by
  intro q;induction q with
  | zero=>simpa [rho,relative] using p0
  | succ q ih=>apply mul_left_cancel₀ (by positivity:(2*(q+6:ℝ))≠0)
               have R:=rec q;rw [ih] at R;linear_combination spectral n q-R

theorem clipped (n q:ℕ)(h:n<q):rho n q=0:=by
  obtain ⟨r,e⟩:=Nat.exists_eq_add_of_lt h;subst q
  clear h
  induction r with
  | zero=>simp [rho,relative,spec,node]
  | succ r ih=>
    rw [show n+(r+1)+1=(n+r+1)+1 by omega]
    change norm₀ n*(((spec n-node (n+r+1))/(((n+r+1:ℕ):ℝ)+6))*relative n (n+r+1))=0
    unfold rho at ih
    linear_combination ((spec n-node (n+r+1))/(((n+r+1:ℕ):ℝ)+6))*ih

#print axioms mellin
#print axioms only_tower
end AdS5CFT4.SUSY.StringTowers
