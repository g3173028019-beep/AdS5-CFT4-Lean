import AdS5CFT4.Localization.BPSTContact
/-! # A nonvanishing genuinely separated sixteen-current insertion
Every injective finite point configuration admits a positive separation.
The polarization polynomial is explicitly nonzero on sixteen distinct
collinear points, and the spacetime/size integral is strictly positive. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.BPSTSeparated
open AdS5CFT4.Protected.Witten BPSTContactBounds BPSTContact
theorem scale {x:J→E4} (inj:Function.Injective x) : ∃δ>0,separated x δ := by
  classical
  let d (p:J×J):ℝ:=if p.1=p.2 then 1 else dist (x p.1) (x p.2)/2
  have D (p:J×J):0<d p:=by unfold d;split_ifs with e;norm_num;exact half_pos (dist_pos.mpr (inj.ne e))
  obtain ⟨j,_,M⟩:=Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  refine ⟨d j,D j,fun u v uv ↦?_⟩
  have m:=M (u,v) (Finset.mem_univ _)
  have E:d (u,v)=dist (x u) (x v)/2:=by simp [d,uv]
  rw [E] at m;linarith
theorem strict_moduli {x:J→E4} (inj:Function.Injective x) : 0<∫z in Ioi (0:ℝ),integrand x z := by
  obtain ⟨δ,d,hs⟩:=scale inj
  have F : ∀ z∈Ioi (0:ℝ),0 < integrand x z:=fun z hz↦div_pos (strict_slice hz x) (pow_pos hz _)
  rw [integral_pos_iff_support_of_nonneg_ae _ (convergent d x hs)]
  · have P : Ioi (0:ℝ)⊆Function.support (integrand x):=fun z hz ↦(F z hz).ne'
    exact lt_of_lt_of_le (show 0<(volume.restrict (Ioi 0)) (Ioi (0:ℝ)) by simp) (measure_mono P)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz;exact (F z hz).le
def code : BPSTBerezin.B→ℕ
  | .inl i=>i.val
  | .inr i=>2+i.val
def coord (s:J):ℝ:=4*(s.2.val:ℝ)+(code s.1:ℝ)
def sample (s:J) : E4:= EuclideanSpace.single 0 (coord s)
theorem distinct : Function.Injective sample := by
  rintro ⟨b,A⟩ ⟨c,C⟩ E
  have H:=congrArg (fun t:E4 ↦t 0) E
  simp only [sample,PiLp.single_apply,ite_true,coord] at H
  have n:4*A.val+code b=4*C.val+code c := by exact_mod_cast H
  cases b <;>cases c <;> simp only [code] at n
  · rename_i i j
    have k:i=j:=by ext;omega
    have l:A=C:=by ext;omega
    simp [k,l]
  · omega
  · omega
  · rename_i i j
    have k:i=j:=by ext;omega
    have l:A=C:=by ext;omega
    simp [k,l]
theorem polarization : pol sample=4^4 := by
  let v:BPSTConnection.X:=fun j ↦if j=0 then 2 else 0
  have E (A:Fin 4) (i:Fin 2) : BPSTBerezin.upper (fun i j ↦sample i j) A i-
      BPSTBerezin.lower (fun i j ↦sample i j) A i=v := by
    ext j;by_cases h:j=0 <;>simp [BPSTBerezin.upper,BPSTBerezin.lower,v,h,sample,coord,code,PiLp.single_apply,eq_comm] <;>ring
  have P (A:Fin 4) : BPSTBerezin.separated (BPSTBerezin.lower (fun i j ↦sample i j) A)
      (BPSTBerezin.upper (fun i j ↦sample i j) A)=BPSTWeylSpin.slash v := by
    ext i j;unfold BPSTBerezin.separated;rw [E]
  unfold pol;simp_rw [P,BPSTWeylSpin.det];norm_num [BPSTConnection.n2,v,Fin.sum_univ_four]
theorem nonzero :
    (∫z in Ioi (0:ℝ),(∫a:E4,measuredInsert z a sample)/(z^5:ℝ))≠0 := by
  obtain ⟨δ,d,hs⟩:=scale distinct
  rw [(full_shape d sample hs).1,polarization]
  have P:=strict_moduli distinct
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr P.ne')) (by norm_num)
#print axioms strict_moduli
#print axioms nonzero
end AdS5CFT4.Localization.BPSTSeparated

