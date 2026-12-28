import AdS5CFT4.Moduli.CoulombThresholdSinglet
/-! One fixed probe D3 color (index zero) is separated from the
other N source colors. A covariantly transformed background projector
selects the literal mixed scalar trace. It is not a charged single-W
operator. The background mask transforms with the chosen vacuum. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Matrix Complex Finset
open scoped BigOperators ComplexConjugate
def probePairIndex{N:ℕ}(j:Fin N):RootPair (N+1):=⟨(0,j.succ),by exact Nat.succ_pos j.val⟩
def probeP(N:ℕ):Color (N+1):=Matrix.diagonal (fun a=>if a=0 then 1 else 0)
def probeQ(N:ℕ):Color (N+1):=Matrix.diagonal (fun a=>if a=0 then 0 else 1)
theorem actual_probe_complement(N:ℕ):probeQ N=1-probeP N:=by
 ext a b
 by_cases E:a=b
 · subst b;by_cases H:a=0 <;>simp [probeP,probeQ,H]
 · simp [probeP,probeQ,E]
def probeTrace{N:ℕ}(X:Color (N+1)):ℂ:=2*(probeP N*X*probeQ N*X).trace
theorem actual_probe_trace_entries{N:ℕ}(X:Color (N+1)):
 probeTrace X=2*∑j:Fin N,X 0 j.succ*X j.succ 0:=by
 unfold probeTrace
 congr 1
 have A:(probeP N*X*probeQ N*X).trace=
    ∑a:Fin (N+1),∑b:Fin (N+1),
    ((if a=0 then (1:ℂ) else 0)*X a b)*(if b=0 then 0 else 1)*X b a:=by
  unfold Matrix.trace
  apply sum_congr rfl;intro a _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply sum_congr rfl;intro b _
  simp only [probeP,probeQ,Matrix.mul_diagonal,Matrix.diagonal_mul]
 rw [A,Fin.sum_univ_succ]
 simp
 rw [Fin.sum_univ_succ]
 simp
lemma probe_root_first{N:ℕ}(r:RootPair (N+1))(j:Fin N)(w:ℂ):
 rootMatrix r w 0 j.succ=
  if r=probePairIndex j then w/(Real.sqrt 2:ℂ) else 0:=by
 have H:(r.val.1=0∧r.val.2=j.succ)↔r=probePairIndex j:=by
  constructor
  · rintro ⟨a,b⟩;exact Subtype.ext (Prod.ext a b)
  · rintro rfl;exact ⟨rfl,rfl⟩
 have K:¬(r.val.2=0∧r.val.1=j.succ):=by
  rintro ⟨a,b⟩
  have T:=r.property
  rw [a] at T
  exact (Fin.not_lt_zero _ T)
 unfold rootMatrix
 simp only [Matrix.add_apply,Matrix.single_apply,H,K,if_false,add_zero]
lemma probe_root_second{N:ℕ}(r:RootPair (N+1))(j:Fin N)(w:ℂ):
 rootMatrix r w j.succ 0=
  if r=probePairIndex j then conj w/(Real.sqrt 2:ℂ) else 0:=by
 have H:(r.val.2= j.succ∧r.val.1=0)↔r=probePairIndex j:=by
  constructor
  · rintro ⟨b,a⟩;exact Subtype.ext (Prod.ext a b)
  · rintro rfl;exact ⟨rfl,rfl⟩
 have K:¬(r.val.1=j.succ∧r.val.2=0):=by
  rintro ⟨a,b⟩
  have T:=r.property
  rw [b] at T
  exact (Fin.not_lt_zero _ T)
 unfold rootMatrix
 simp only [Matrix.add_apply,Matrix.single_apply,H,K,if_false,zero_add]
lemma actual_probe_scalar_first{N:ℕ}(d:Fin (N+1)→ℝ)(w:RootPair (N+1)→ℂ)(j:Fin N):
 scalarField d w 0 j.succ=w (probePairIndex j)/(Real.sqrt 2:ℂ):=by
 unfold scalarField
 simp [Matrix.add_apply,Matrix.sum_apply,Matrix.diagonal_apply,Fin.succ_ne_zero j,Ne.symm (Fin.succ_ne_zero j),
   probe_root_first]
lemma actual_probe_scalar_second{N:ℕ}(d:Fin (N+1)→ℝ)(w:RootPair (N+1)→ℂ)(j:Fin N):
 scalarField d w j.succ 0=conj (w (probePairIndex j))/(Real.sqrt 2:ℂ):=by
 unfold scalarField
 simp [Matrix.add_apply,Matrix.sum_apply,Matrix.diagonal_apply,Fin.succ_ne_zero j,Ne.symm (Fin.succ_ne_zero j),
   probe_root_second]
theorem actual_probe_scalar_trace{N:ℕ}(d:Fin (N+1)→ℝ)(w:RootPair (N+1)→ℂ):
 probeTrace (scalarField d w)=∑j:Fin N,(‖w (probePairIndex j)‖^2:ℝ):=by
 rw [actual_probe_trace_entries]
 simp_rw [actual_probe_scalar_first,actual_probe_scalar_second]
 rw [mul_sum,Complex.ofReal_sum]
 apply sum_congr rfl;intro j _
 have Q:((Real.sqrt 2:ℝ):ℂ)^2=2:=by rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num
 have R:((Real.sqrt 2:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'
 rw [Complex.ofReal_pow,←Complex.mul_conj']
 field_simp [R]
 linear_combination -(w (probePairIndex j)*conj (w (probePairIndex j)))*Q
def probeSingletTrace{N:ℕ}(d:Fin 6→Fin (N+1)→ℝ)(B:RootPair (N+1)→FullScalarFrame)
 (W:RootPair (N+1)→Fin 5→ℂ):ℂ:=∑I:Fin 6,probeTrace (trueFields d B W I)
theorem actual_probe_singlet_trace{N:ℕ}(d:Fin 6→Fin (N+1)→ℝ)(B:RootPair (N+1)→FullScalarFrame)
 (W:RootPair (N+1)→Fin 5→ℂ):
 probeSingletTrace d B W=∑I:Fin 6,∑j:Fin N,(‖modeValue B W I (probePairIndex j)‖^2:ℝ):=by
 unfold probeSingletTrace trueFields
 simp_rw [actual_probe_scalar_trace]
 rw [Complex.ofReal_sum]
#print axioms actual_probe_scalar_trace
#print axioms actual_probe_singlet_trace
end AdS5CFT4.Moduli.CoulombThreshold
