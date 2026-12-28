import AdS5CFT4.Protected.EqualScalarExchangeUniqueness
/-! A true homogeneous scalar solution in the invariant C² regular
class is zero. The normalizable v^(n+1) factor is stripped from
the actual coordinate KG, and the resulting Jacobi-type equation
is precisely the positive energy equation checked independently.
No existence claim for arbitrary Green distributions. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Set Witten Witten.Contact Extreme

def factored(n:ℕ)(g:ℝ→ℝ)(v:ℝ):ℝ:=v^(n+1)*g v
lemma power_d(j:ℕ)(v:ℝ):deriv (fun x:ℝ=>x^j) v=(j:ℝ)*v^(j-1):=by
 simpa using ((hasDerivAt_id v).pow j).deriv

lemma power_d2(n:ℕ)(v:ℝ):
 deriv (deriv (fun x:ℝ=>x^(n+1))) v=((n:ℝ)+1)*(n:ℝ)*v^(n-1):=by
 have D:(deriv (fun x:ℝ=>x^(n+1)))=fun x=>((n:ℝ)+1)*x^n:=by
   funext x
   rw [power_d]
   simp
 rw [D]
 simpa [mul_assoc] using (((hasDerivAt_id v).pow n).const_mul ((n:ℝ)+1)).deriv

lemma factored_d(n:ℕ)(g:ℝ→ℝ)(hg:ContDiff ℝ 2 g)(v:ℝ):
 v*deriv (factored n g) v=v^(n+1)*(((n:ℝ)+1)*g v+v*deriv g v):=by
 unfold factored
 have H:ContDiffAt ℝ 2 (fun x:ℝ=>x^(n+1)) v:=(contDiff_id.pow _).contDiffAt
 rw [first_mul H hg.contDiffAt,power_d]
 simp only [Nat.add_one_sub_one,Nat.cast_succ,pow_succ v n]
 ring

lemma factored_dd(n:ℕ)(g:ℝ→ℝ)(hg:ContDiff ℝ 2 g)(v:ℝ):
 v^2*deriv (deriv (factored n g)) v=
 v^(n+1)*(((n:ℝ)+1)*(n:ℝ)*g v+2*((n:ℝ)+1)*v*deriv g v+v^2*deriv (deriv g) v):=by
 unfold factored
 have H:ContDiffAt ℝ 2 (fun x:ℝ=>x^(n+1)) v:=(contDiff_id.pow _).contDiffAt
 rw [second_mul H hg.contDiffAt,power_d2,power_d]
 simp only [Nat.add_one_sub_one,Nat.cast_succ]
 cases n with
 | zero=>norm_num <;>ring
 | succ n=>simp only [Nat.add_one_sub_one,Nat.cast_succ,pow_succ v];ring

theorem actual_factored_KG(n:ℕ)(a b X:E4){z:ℝ}(hz:0<z)(g:ℝ→ℝ)(hg:ContDiff ℝ 2 g):
 op (n+1) (fun w y=>factored n g (vPair a b w y)) z X=
 -4*(vPair a b z X)^(n+2)*
 ((vPair a b z X)*(1-vPair a b z X)*deriv (deriv g) (vPair a b z X)+
  drift n (vPair a b z X)*deriv g (vPair a b z X)-((n:ℝ)+1)^2*g (vPair a b z X)):=by
 have H:ContDiff ℝ 2 (factored n g):=(contDiff_id.pow _).mul hg
 unfold op
 rw [actual_invariant_lap _ _ _ hz _ H.contDiffAt]
 let v:=vPair a b z X
 change -(4*v^2*(1-v)*deriv (deriv (factored n g)) v-4*v*(1+v)*deriv (factored n g) v)+massSq (n+1)*factored n g v=_
 rw [show -(4*v^2*(1-v)*deriv (deriv (factored n g)) v-4*v*(1+v)*deriv (factored n g) v)=
    -4*(1-v)*(v^2*deriv (deriv (factored n g)) v)+4*(1+v)*(v*deriv (factored n g) v) by ring,
    factored_d n g hg,factored_dd n g hg]
 unfold factored massSq drift
 change -4*(1-v)*_+4*(1+v)*_+_ = -4*v^(n+2)*_
 rw [show n+2=n+1+1 by omega,pow_succ v (n+1)]
 push_cast
 ring

theorem physical_homogeneous_unique(n:ℕ){a b:E4}(hab:a≠b)(g:ℝ→ℝ)(hg:ContDiff ℝ 2 g)
 (eq:∀z:ℝ,0<z→∀X:E4,op (n+1) (fun w y=>factored n g (vPair a b w y)) z X=0):
 Set.EqOn g (fun _=>0) (Icc 0 1):=by
 let A:=fun v:ℝ=>v*(1-v)*deriv (deriv g) v+drift n v*deriv g v
 let B:=fun v:ℝ=>((n:ℝ)+1)^2*g v
 have P:Set.EqOn A B (Ioo 0 1):=by
   intro v hv
   obtain ⟨z,hz,E⟩:=every_invariant hab (show v∈Ioc 0 1 from ⟨hv.1,hv.2.le⟩)
   have J:=eq z hz (midpoint ℝ a b)
   rw [actual_factored_KG n a b _ hz g hg,E] at J
   have Q: -4*v^(n+2)≠0:=by have H:=hv.1;positivity
   have U: A v-B v=0:=(mul_eq_zero.mp J).resolve_left Q
   exact sub_eq_zero.mp U
 have hd:ContDiff ℝ 1 (deriv g):=by apply ContDiff.deriv';norm_num;exact hg
 have hdd:ContDiff ℝ 0 (deriv (deriv g)):=by apply ContDiff.deriv';norm_num;exact hd
 have AC:Continuous A:=by
   unfold A drift
   fun_prop (disch:=first | exact hd.continuous | exact hdd.continuous)
 have BC:Continuous B:=continuous_const.mul hg.continuous
 have K:=P.closure AC BC
 rw [closure_Ioo (show (0:ℝ)≠1 by norm_num)] at K
 exact true_invariant_uniqueness n g hg K

#print axioms actual_factored_KG
#print axioms physical_homogeneous_unique
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
