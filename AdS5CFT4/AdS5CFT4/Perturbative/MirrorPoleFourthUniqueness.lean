import AdS5CFT4.Perturbative.MirrorPoleLocalPart
/-! Uniqueness of the actual four Laurent singular coefficients
against a continuous regular remainder, by successive genuine
punctured-neighborhood limits. No formal residue oracle. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorPolePeriod
open Complex Filter Finset Set Polynomial
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem equality_at_puncture {f g:ℂ→ℂ}{p:ℂ}(F:ContinuousAt f p)(G:ContinuousAt g p)
    (E:f=ᶠ[𝓝[≠] p] g):f p=g p:=by
  have A:Tendsto f (𝓝 p) (𝓝 (f p)):=F
  have B:Tendsto g (𝓝 p) (𝓝 (g p)):=G
  exact tendsto_nhds_unique (A.mono_left nhdsWithin_le_nhds)
    ((B.mono_left nhdsWithin_le_nhds).congr' E.symm)

theorem leading_const_zero (a:ℂ)(f r:ℂ→ℂ)(F:ContinuousAt f 0)(R:ContinuousAt r 0)
    (E:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),a+z*f z=z*r z):a=0:=by
  have A:ContinuousAt (fun z:ℂ=>a+z*f z) 0:=continuousAt_const.add (continuousAt_id.mul F)
  have B:ContinuousAt (fun z:ℂ=>z*r z) 0:=continuousAt_id.mul R
  have C:=equality_at_puncture A B E
  simpa using C

theorem fourth_coeff_unique (a b c d:ℂ)(r:ℂ→ℂ)(R:ContinuousAt r 0)
    (E:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),a+b*z+c*z^2+d*z^3=z^4*r z):
    a=0∧b=0∧c=0∧d=0:=by
  have U(k:ℕ):ContinuousAt (fun z:ℂ=>z^k*r z) 0:=(continuousAt_id.pow _).mul R
  have A:a=0:=by
    apply leading_const_zero a (fun z=>b+c*z+d*z^2) (fun z=>z^3*r z) (by fun_prop) (U 3)
    filter_upwards [E] with z Z
    linear_combination Z
  have E2:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),b+c*z+d*z^2=z^3*r z:=by
    filter_upwards [E,self_mem_nhdsWithin] with z Z Z0
    have N:z≠0:=Z0
    rw [A] at Z
    apply mul_left_cancel₀ N
    linear_combination Z
  have B:b=0:=by
    apply leading_const_zero b (fun z=>c+d*z) (fun z=>z^2*r z) (by fun_prop) (U 2)
    filter_upwards [E2] with z Z
    linear_combination Z
  have E3:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),c+d*z=z^2*r z:=by
    filter_upwards [E2,self_mem_nhdsWithin] with z Z Z0
    have N:z≠0:=Z0
    rw [B] at Z
    apply mul_left_cancel₀ N
    linear_combination Z
  have C:c=0:=by
    apply leading_const_zero c (fun _=>d) (fun z=>z*r z) continuousAt_const (by simpa only [pow_one] using U 1)
    filter_upwards [E3] with z Z
    linear_combination Z
  have E4:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),d=z*r z:=by
    filter_upwards [E3,self_mem_nhdsWithin] with z Z Z0
    have N:z≠0:=Z0
    rw [C] at Z
    apply mul_left_cancel₀ N
    linear_combination Z
  have D:=equality_at_puncture (f:=fun _=>d) continuousAt_const (continuousAt_id.mul R) E4
  exact ⟨A,B,C,by simpa using D⟩

theorem four_sum {n:ℕ}(N:n=4)(c:Fin n→ℂ)(z:ℂ):
    (∑j:Fin n,c j/z^(n-j.val))=
        c ⟨0,by omega⟩/z^4+c ⟨1,by omega⟩/z^3+
        c ⟨2,by omega⟩/z^2+c ⟨3,by omega⟩/z:=by
  subst n
  rw [Fin.sum_univ_four]
  norm_num

theorem firstCoeff_four(n:ℂ→ℕ)(c:(p:ℂ)→Fin (n p)→ℂ){p:ℂ}(N:n p=4):
    firstCoefficient n c p=c p ⟨3,by omega⟩:=by
  unfold firstCoefficient
  rw [Finset.sum_eq_single ⟨3,by omega⟩]
  · simp [N]
  · intro j _ J
    have K:n p-j.val≠1:=by
      intro E;apply J;apply Fin.ext;change j.val=3;omega
    rw [if_neg K]
  · simp
end AdS5CFT4.Perturbative.MirrorPolePeriod
#print axioms AdS5CFT4.Perturbative.MirrorPolePeriod.fourth_coeff_unique
