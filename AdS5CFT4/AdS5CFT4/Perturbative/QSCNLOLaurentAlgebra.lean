import AdS5CFT4.Perturbative.QSCNLOLaurentProjectors

/-! The H/K gluing projections and multiplication by the actual
periodic source preserve the absolutely summable Laurent class.
This uses true bilateral convolution with absolutely justified
reindexing, not formal manipulation of infinite Laurent series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex
open AdS5CFT4.Perturbative.QSC.Curvature (mode mode_norm mode_add)
set_option backward.isDefEq.respectTransparency false

def conv(c d:ℤ→ℂ)(k:ℤ):ℂ:=∑' j:ℤ,c j*d (k-j)

def sumReindex:(ℤ×ℤ)≃(ℤ×ℤ) where
  toFun p:=(p.2,p.1-p.2)
  invFun p:=(p.1+p.2,p.1)
  left_inv p:=by rcases p with ⟨k,j⟩;simp
  right_inv p:=by rcases p with ⟨j,l⟩;simp

theorem conv_double_abs(c d:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(D:Summable fun k=>‖d k‖):
    Summable (fun p:ℤ×ℤ=>‖c p.2*d (p.1-p.2)‖):=by
  have H:=C.mul_of_nonneg D (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
  have J:=H.comp_injective sumReindex.injective
  simpa [sumReindex,norm_mul,Function.comp_def] using J

theorem conv_abs(c d:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(D:Summable fun k=>‖d k‖):
    Summable (fun k=>‖conv c d k‖):=by
  have A:=conv_double_abs c d C D
  apply A.prod.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro k
  exact norm_tsum_le_tsum_norm (A.prod_factor k)

def doubled(c d:ℤ→ℂ)(θ:ℝ)(p:ℤ×ℤ):ℂ:=
  (c p.1*mode p.1 θ)*(d p.2*mode p.2 θ)

theorem measured_double(c d:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(D:Summable fun k=>‖d k‖)(θ:ℝ):
    (∑'p:ℤ×ℤ,doubled c d θ p)=measured c θ*measured d θ:=by
  let f:=fun k:ℤ=>c k*mode k θ
  let h:=fun k:ℤ=>d k*mode k θ
  have J:Summable (fun p:ℤ×ℤ=>‖doubled c d θ p‖):=by
    simpa [doubled,norm_mul,mode_norm] using
      C.mul_of_nonneg D (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
  rw [J.of_norm.tsum_prod]
  unfold measured
  calc
    _=∑'k:ℤ,(f k)*(∑'l:ℤ,h l):=by
      apply tsum_congr
      intro k
      change (∑' l:ℤ,f k*h l)=f k*(∑'l:ℤ,h l)
      exact tsum_mul_left
    _=_:=tsum_mul_right

def mixedMode(c d:ℤ→ℂ)(θ:ℝ)(p:ℤ×ℤ):ℂ:=
  (c p.2*d (p.1-p.2))*mode p.1 θ

theorem mixed_reindex(c d:ℤ→ℂ)(θ:ℝ)(p:ℤ×ℤ):
    mixedMode c d θ p=doubled c d θ (sumReindex p):=by
  unfold mixedMode doubled
  change c p.2*d (p.1-p.2)*mode p.1 θ=c p.2*mode p.2 θ*(d (p.1-p.2)*mode (p.1-p.2) θ)
  have M:mode p.1 θ=mode p.2 θ*mode (p.1-p.2) θ:=by
    rw [←mode_add];congr 1;omega
  rw [M]
  ring

theorem mixed_total(c d:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(D:Summable fun k=>‖d k‖)(θ:ℝ):
    (∑'p:ℤ×ℤ,mixedMode c d θ p)=measured c θ*measured d θ:=by
  simp_rw [mixed_reindex]
  rw [sumReindex.tsum_eq (doubled c d θ)]
  exact measured_double c d C D θ

theorem mixed_outer(c d:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(D:Summable fun k=>‖d k‖)(θ:ℝ):
    (∑'p:ℤ×ℤ,mixedMode c d θ p)=measured (conv c d) θ:=by
  have J:Summable (fun p:ℤ×ℤ=>‖mixedMode c d θ p‖):=by
    simpa [mixedMode,norm_mul,mode_norm] using conv_double_abs c d C D
  rw [J.of_norm.tsum_prod]
  unfold measured conv
  apply tsum_congr
  intro k
  change (∑' j:ℤ,(c j*d (k-j))*mode k θ)=(∑'j:ℤ,c j*d (k-j))*mode k θ
  exact tsum_mul_right

theorem measured_conv(c d:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(D:Summable fun k=>‖d k‖)(θ:ℝ):
    measured (conv c d) θ=measured c θ*measured d θ:=
  (mixed_outer c d C D θ).symm.trans (mixed_total c d C D θ)

theorem measured_add(c d:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(D:Summable fun k=>‖d k‖)(θ:ℝ):
    measured (fun k=>c k+d k) θ=measured c θ+measured d θ:=by
  unfold measured
  simp_rw [add_mul]
  exact ((measured_abs c C θ).of_norm).tsum_add ((measured_abs d D θ).of_norm)

theorem measured_scale(c:ℤ→ℂ)(a:ℂ)(θ:ℝ):
    measured (fun k=>a*c k) θ=a*measured c θ:=by
  unfold measured
  rw [←tsum_mul_left]
  apply tsum_congr;intro k;ring

structure Data where
  coeff:ℤ→ℂ
  absSum:Summable fun k=>‖coeff k‖

def Data.read(c:Data)(θ:ℝ):ℂ:=measured c.coeff θ

def Data.add(c d:Data):Data:=⟨fun k=>c.coeff k+d.coeff k,
  (c.absSum.add d.absSum).of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>norm_add_le _ _)⟩

def Data.scale(a:ℂ)(c:Data):Data:=⟨fun k=>a*c.coeff k,by
  simpa [norm_mul] using c.absSum.mul_left ‖a‖⟩

def Data.mul(c d:Data):Data:=⟨conv c.coeff d.coeff,conv_abs _ _ c.absSum d.absSum⟩

theorem Data.read_add(c d:Data)(θ:ℝ):(c.add d).read θ=c.read θ+d.read θ:=
  measured_add _ _ c.absSum d.absSum θ

theorem Data.read_scale(a:ℂ)(c:Data)(θ:ℝ):(c.scale a).read θ=a*c.read θ:=measured_scale _ _ _

theorem Data.read_mul(c d:Data)(θ:ℝ):(c.mul d).read θ=c.read θ*d.read θ:=
  measured_conv _ _ c.absSum d.absSum θ

def Data.neg(c:Data):Data:=c.scale (-1)
def Data.sub(c d:Data):Data:=c.add d.neg

theorem Data.read_neg(c:Data)(θ:ℝ):c.neg.read θ= -c.read θ:=by
  rw [Data.neg,Data.read_scale,neg_one_mul]

theorem Data.read_sub(c d:Data)(θ:ℝ):(c.sub d).read θ=c.read θ-d.read θ:=by
  rw [Data.sub,Data.read_add,Data.read_neg,sub_eq_add_neg]

#print axioms measured_conv
#print axioms Data.read_mul
end AdS5CFT4.Perturbative.QSC.NLOLaurent
