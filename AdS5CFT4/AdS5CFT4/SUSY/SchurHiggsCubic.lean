import AdS5CFT4.SUSY.SchurHiggsRankTwo
/-! A genuinely new independent invariant appears beyond gauge rank
two: a nonzero traceless commuting diagonal triple with all degree-two
trace invariants zero but cubic trace nonzero. This excludes even an
arbitrary function of the three quadratic invariants, not just a
polynomial ansatz. Extends to every N≥3 by zero diagonal embedding. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset Matrix
def ωc:ℂ:=(-1+Complex.I*(Real.sqrt 3:ℂ))/2
lemma omega_quad:ωc^2+ωc+1=0:=by
 have S:((Real.sqrt 3:ℂ))^2=3:=by exact_mod_cast Real.sq_sqrt (show 0≤(3:ℝ) by norm_num)
 have I:=Complex.I_sq
 unfold ωc
 linear_combination (norm:=ring_nf) -S/4+I*((Real.sqrt 3:ℂ)^2)/4
lemma omega_cube:ωc^3=1:=by linear_combination (ωc-1)*omega_quad
lemma omega_four:ωc^4=ωc:=by rw [pow_succ,omega_cube,one_mul]
lemma omega_six:ωc^6=1:=by rw [show (6:ℕ)=3*2 by decide,pow_mul,omega_cube,one_pow]
def diagVec(n:ℕ)(i:Fin (n+3)):ℂ:=
 if i.val=0 then 1 else if i.val=1 then ωc else if i.val=2 then ωc^2 else 0
def cubicProbe(n:ℕ):Matrix (Fin (n+3)) (Fin (n+3)) ℂ:=diagonal (diagVec n)
lemma trace_probe1(n:ℕ):trace (cubicProbe n)=0:=by
 unfold cubicProbe;rw [trace_diagonal]
 simp [diagVec,Fin.sum_univ_succ]
 linear_combination omega_quad
lemma diag_pow {m:ℕ}(v:Fin m→ℂ)(k:ℕ):diagonal v^k=diagonal (fun i=>v i^k):=by
 induction k with
 | zero=>simp [Matrix.diagonal_one]
 | succ k ih=>rw [pow_succ,ih,Matrix.diagonal_mul_diagonal];congr 1 <;>funext i <;>rw [pow_succ]
lemma trace_probe_pow(n e:ℕ)(H:0<e):
 trace (cubicProbe n^e)=1+ωc^e+(ωc^2)^e:=by
 unfold cubicProbe;rw [diag_pow,trace_diagonal]
 simp [diagVec,Fin.sum_univ_succ,zero_pow H.ne'] <;>ring
lemma trace_probe2(n:ℕ):trace (cubicProbe n^2)=0:=by
 rw [trace_probe_pow n 2 (by decide),←pow_mul];norm_num
 rw [omega_four];linear_combination omega_quad
lemma trace_probe3(n:ℕ):trace (cubicProbe n^3)=3:=by
 rw [trace_probe_pow n 3 (by decide),omega_cube,←pow_mul];norm_num
 rw [omega_six];norm_num
abbrev CMat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def QQ {N:ℕ}(q r:CMat N):ℂ × ℂ × ℂ:=(trace (q*q),trace (q*r),trace (r*r))
theorem actual_independence(n:ℕ):
 ∃q r Q R:CMat (n+3),trace q=0 ∧ trace r=0 ∧ trace Q=0 ∧ trace R=0 ∧
 q*r=r*q ∧ Q*R=R*Q ∧ QQ q r=QQ Q R ∧ trace (q^3)≠trace (Q^3):=by
 refine ⟨0,0,cubicProbe n,0,?_⟩
 have H1:=trace_probe1 n
 have H2:=trace_probe2 n
 have H3:=trace_probe3 n
 simp [QQ,H1,←pow_two,H2,H3]
theorem no_quadratic_function(n:ℕ):
 ¬∃G:ℂ × ℂ × ℂ → ℂ,∀q r:CMat (n+3),trace q=0→trace r=0→q*r=r*q→
   G (QQ q r)=trace (q^3):=by
 rintro ⟨G,H⟩
 obtain ⟨q,r,Q,R,hq,hr,hQ,hR,hqr,hQR,hGram,hCube⟩:=actual_independence n
 exact hCube ((H q r hq hr hqr).symm.trans ((congrArg G hGram).trans (H Q R hQ hR hQR)))
#print axioms omega_quad
#print axioms actual_independence
#print axioms no_quadratic_function
end AdS5CFT4.SUSY.Schur
