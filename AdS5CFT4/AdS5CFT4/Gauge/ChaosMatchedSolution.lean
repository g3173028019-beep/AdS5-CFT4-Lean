import AdS5CFT4.Gauge.ChaosPhysicalGlue
/-! # A single matched classical gravity field on the whole radial interval
For any nonexceptional source-normalized point or any genuine pole,
the two shots give one field differentiable through the interior seam;
the original KS equation follows with either physical momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Real Set Filter Rad Euler
open scoped Topology
private theorem collinear {x y:ℂ × ℂ} (xn:x≠0) (z:det x y=0):∃c:ℂ,y=c•x:=by
  unfold det at z
  by_cases n:x.1=0
  · have b:x.2≠0:=by intro e;apply xn;ext1 <;>assumption
    refine ⟨y.2/x.2,?_⟩;ext1
    · change y.1=y.2/x.2*x.1;rw [n,mul_zero];rw [n,zero_mul,zero_sub,neg_eq_zero] at z;exact (mul_eq_zero.mp z).resolve_left b
    · change y.2=y.2/x.2*x.2;field_simp [b]
  · refine ⟨y.1/x.1,?_⟩;ext1
    · change y.1=y.1/x.1*x.1;field_simp [n]
    · change y.2=y.1/x.1*x.2;field_simp [n];linear_combination z
def up (n s:ℝ) (p:Param) (a b:ℂ) (t:ℝ):ℂ × ℂ:=
  a•Uwave p 1 (sol 1 s (UG p 1 0)) t+b•Uwave p 0 (sol 1 n (UG p 0 1)) t
def down (h:ℝ) (p:Param) (t:ℝ):ℂ × ℂ:=Hwave p (sol 0 h (HG p)) t
theorem up_mid (n s:ℝ) (p:Param) (a b:ℂ):up n s p a b m=a•boundary s 1 0 p+b•boundary n 0 1 p:=by unfold up m;rw [umatch,umatch];rfl
theorem down_mid (h:ℝ) (p:Param):down h p m=horizon h p:=hmatch p _
private theorem scale_slope (p:Param) (u c:ℂ) (x:ℂ × ℂ):slope p u (c•x)=c•slope p u x:=by
  simpa only [zero_smul,add_zero] using linear_slope p u c 0 x 0
theorem assembled {h n s:ℝ} {p:Param} {a b:ℂ} (g:good h n s p) (H:horizon h p≠0)
  (nonzero:a≠0 ∨ b≠0) (same:det (horizon h p) (a•boundary s 1 0 p+b•boundary n 0 1 p)=0):
    ∃c:ℂ,c≠0 ∧ ∃W:ℝ→ℂ × ℂ,physical p W IV ∧
      (∀u:ℝ,u≤m→W u=up n s p a b u) ∧ (∀u:ℝ,m≤u→W u=c•down h p u):=by
  obtain ⟨D,v,e,hh,nn,ss,ind⟩:=g
  obtain ⟨c,C⟩:=collinear H same
  let U:=up n s p a b
  let Hh:=fun t:ℝ=>c•down h p t
  have M:U m=Hh m:=(up_mid n s p a b).trans (C.trans (by dsimp only [Hh];rw [down_mid]))
  have cn:c≠0:=by
    intro z;rw [z,zero_smul] at C
    have col (x y:ℂ × ℂ):det (a•x+b•y) y=a*det x y ∧ det x (a•x+b•y)=b*det x y:=by
      simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];constructor <;>ring
    obtain ⟨x,y⟩:=col (boundary s 1 0 p) (boundary n 0 1 p)
    rw [C] at x y;simp only [det,Prod.fst_zero,Prod.snd_zero,zero_mul,mul_zero,sub_self] at x y
    rcases nonzero with nz|nz
    · exact (mul_ne_zero nz ind) x.symm
    · exact (mul_ne_zero nz ind) y.symm
  have l:physical p U (Ioo (0:ℝ) m):=linear_physical a b (u_on_shell D 1 0 ss) (u_on_shell D 0 1 nn)
  have k:physical p Hh (Ioo m (1:ℝ)):=by
    intro u hu;change HasDerivAt Hh (slope p (u:ℂ) (c•down h p u)) u
    rw [scale_slope];exact ((h_on_shell D hh) u hu).const_smul c
  have sub : IV ⊆ Ioi (0:ℝ) := fun _ hv=>hv.1
  have UC:ContinuousOn U IV:=((u_cont 1 _).mono sub).const_smul a |>.add (((u_cont 0 _).mono sub).const_smul b)
  have HC:ContinuousOn Hh IV:=((Hclosed p _).continuousOn).const_smul c
  refine ⟨c,cn,join U Hh,glue UC HC M l k,fun t ht=>if_pos ht,?_⟩
  intro t ht;rcases ht.eq_or_lt with e|e
  · subst t;simpa only [join,if_pos (le_refl m)] using M
  · exact if_neg (not_le.mpr e)
theorem physical_response {h n s:ℝ} {p:Param} (g:good h n s p) (den:DEN h n p≠0):
    ∃c:ℂ,c≠0 ∧ ∃W:ℝ→ℂ × ℂ,physical p W IV ∧
      (∀u:ℝ,u≤m→W u=up n s p 1 (retarded h n s p) u) ∧ (∀u:ℝ,m≤u→W u=c•down h p u):=by
  have H:horizon h p≠0:=by intro a;apply den;unfold DEN Evans;rw [a];simp [det]
  apply assembled g H (Or.inl one_ne_zero)
  rw [one_smul];exact (readout h n s den).mpr rfl
theorem physical_pole_mode {h n s:ℝ} {p:Param} (g:good h n s p) (den:DEN h n p=0) (num:NUM h s p≠0):
    ∃c:ℂ,c≠0 ∧ ∃W:ℝ→ℂ × ℂ,physical p W IV ∧
      (∀u:ℝ,u≤m→W u=up n s p 0 1 u) ∧ (∀u:ℝ,m≤u→W u=c•down h p u):=by
  have H:horizon h p≠0:=by intro a;apply num;unfold NUM Evans;rw [a];simp [det]
  apply assembled g H (Or.inr one_ne_zero)
  simp only [zero_smul,one_smul,zero_add];unfold DEN Evans at den;exact den
#print axioms physical_response
#print axioms physical_pole_mode
end AdS5CFT4.Gauge.Chaos.Detune.Code
