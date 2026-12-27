import ReinasLlegadaSeis.HojaDiscoA

/-!
# L4, segunda parte: el Gram de la hoja en el disco

En las etiquetas `Lado s` (filas y columnas) el Gram corregido de la hoja es W(z) = 1 + z·A + P, donde A es la
matriz axial centrada y P el proyector constante. Como A·P = P·A = 0, det W = 2·det(1 + zA) y
1 − W⁻¹ + Π = (1 + zA)⁻¹(zA) + P/2 + Π. De ahí salen la holomorfía y la cota O(1/s) del campo en |z| ≤ R.
-/

namespace ReinasLlegadaSeis
open Finset Filter Topology Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasComponentes ReinasComponentes.Llegada ReinasDiscos ReinasMetas.Exterior
open ReinasRefina (DatosRama ejesF ejesC)
open ReinasFibras.Tubo (sitios aristas detRama soporteGram)
open ReinasDiscos.Ancla (Clase logRaiz determinante)
open ReinasCatalogo (Canonico.axial Canonico.libre)
open ReinasCatalogo.Masa (Lado)
open ReinasC2Pesos.Torres (camino base lineas)
open ReinasSaldo.Torres (par inyectiva situado)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {s : ℕ} {D : Fin s → Fin s → ℝ}

/-- Las líneas de la hoja, etiquetadas por filas y columnas. -/
def hdLinea : Lado s → lineas s
  | .inl i => ⟨i.val,(ReinasSaldo.Torres.ejes s s _).mpr (.inl ⟨i,rfl⟩)⟩
  | .inr j => ⟨s+j.val,(ReinasSaldo.Torres.ejes s s _).mpr (.inr ⟨j,rfl⟩)⟩

theorem hdLineaBiy : Function.Bijective (hdLinea (s:=s)) := by
  constructor
  · rintro (i|i) (j|j) h <;> have h' := congrArg Subtype.val h <;> simp only [hdLinea] at h'
    · exact congrArg _ (Fin.ext h')
    · have := i.isLt; omega
    · have := j.isLt; omega
    · exact congrArg _ (Fin.ext (by omega))
  · rintro ⟨k,hk⟩
    rcases (ReinasSaldo.Torres.ejes s s k).mp hk with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr j,rfl⟩

def hdEtiqueta (s : ℕ) : Lado s ≃ lineas s := Equiv.ofBijective hdLinea hdLineaBiy

/-- Suma sobre los átomos de la hoja. -/
theorem hdSuma (f : Finset ℕ → ℂ) :
    ∑ a ∈ fibrasFila (catalogo s (lineas s)) (lineas s), f a = ∑ x : Fin s × Fin s, f (par s x) := by
  have h : fibrasFila (catalogo s (lineas s)) (lineas s) =
      univ.image (par (s:=s) s) := by
    ext a
    rw [fibrasFila,mem_filter,catalogoHoja,base,ReinasSaldo.Torres.atomos,mem_image]
    constructor
    · exact fun h => h.1
    · rintro ⟨x,_,rfl⟩
      exact ⟨⟨x,mem_univ _,rfl⟩,situado x⟩
  rw [h,sum_image (inyectiva (le_refl s)).injOn]

/-- El proyector constante de la hoja. -/
def hdP (s : ℕ) : Matrix (Lado s) (Lado s) ℂ := proyUno (fun _ => 1) s

theorem hdGram (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1) (z : ℂ) :
    (ReinasDoble.Equilibrio.gramAxial (catalogo s (lineas s)) (lineas s) (ejesF s (lineas s))
      (ejesC s (lineas s)) s (camino D) z).submatrix (hdEtiqueta s) (hdEtiqueta s) =
      1 + z • Canonico.axial D + hdP s := by
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast h.tam.ne'
  have hsr : (s:ℝ) ≠ 0 := by exact_mod_cast h.tam.ne'
  have hF (k : ℕ) : k ∈ ejesF s (lineas s) ↔ k < s := by
    rw [filasHoja,ReinasC2Pesos.Torres.filas,mem_image]
    exact ⟨by rintro ⟨i,_,rfl⟩; exact i.isLt,fun h => ⟨⟨k,h⟩,mem_univ _,rfl⟩⟩
  have hC' (k : ℕ) : k ∈ ejesC s (lineas s) ↔ s ≤ k ∧ k < 2*s := by
    rw [columnasHoja,ReinasC2Pesos.Torres.cols,mem_image]
    exact ⟨by rintro ⟨i,_,rfl⟩; omega,fun h => ⟨⟨k-s,by omega⟩,mem_univ _,by simp; omega⟩⟩
  have hr0 (i : Fin s) : ∑ j, ((s:ℂ)⁻¹ + (centrada D (i,j):ℂ)*z) = 1 := by
    have h0 : ∑ j, centrada D (i,j) = 0 := by
      simp [centrada,sum_sub_distrib,hf i,mul_inv_cancel₀ hsr]
    rw [sum_add_distrib,← sum_mul,← Complex.ofReal_sum,h0]
    simp [mul_inv_cancel₀ hs]
  have hc0 (j : Fin s) : ∑ i, ((s:ℂ)⁻¹ + (centrada D (i,j):ℂ)*z) = 1 := by
    have h0 : ∑ i, centrada D (i,j) = 0 := by
      simp [centrada,sum_sub_distrib,hc j,mul_inv_cancel₀ hsr]
    rw [sum_add_distrib,← sum_mul,← Complex.ofReal_sum,h0]
    simp [mul_inv_cancel₀ hs]
  have hp (k l : ℕ) : (∑ a ∈ ramaFila (catalogo s (lineas s)) (lineas s) k, if l ∈ a then camino D a z else 0) =
      ∑ i : Fin s, ∑ j : Fin s, if k ∈ par s (i,j) then
        (if l ∈ par s (i,j) then ((s:ℂ)⁻¹ + (centrada D (i,j):ℂ)*z) else 0) else 0 := by
    rw [ramaFila,sum_filter,hdSuma,Fintype.sum_prod_type]
    simp only [ReinasC2Pesos.Torres.valor]
  have m1 (i : Fin s) (x : Fin s × Fin s) : i.val ∈ par s x ↔ x.1 = i := by
    simp only [par,mem_insert,mem_singleton,Fin.ext_iff]; omega
  have m2 (j : Fin s) (x : Fin s × Fin s) : s+j.val ∈ par s x ↔ x.2 = j := by
    simp only [par,mem_insert,mem_singleton,Fin.ext_iff]; omega
  have q1 (i : Fin s) : ((if i.val < s then 1 else 0) - if s ≤ i.val ∧ i.val < 2*s then 1 else 0 : ℂ) = 1 := by
    rw [if_pos i.isLt,if_neg (by omega),sub_zero]
  have q2 (j : Fin s) :
      ((if s+j.val < s then 1 else 0) - if s ≤ s+j.val ∧ s+j.val < 2*s then 1 else 0 : ℂ) = -1 := by
    rw [if_neg (by omega),if_pos ⟨by omega,by omega⟩,zero_sub]
  apply Matrix.ext
  rintro (i|j) (k|l) <;>
    simp only [Matrix.submatrix_apply,ReinasDoble.Equilibrio.gramAxial,ReinasDoble.Equilibrio.entrada,
      hdEtiqueta,Equiv.ofBijective_apply,hdLinea,hp,m1,m2,ReinasDoble.Equilibrio.signo,hF,hC',Matrix.add_apply,
      Matrix.smul_apply,Matrix.one_apply,hdP,proyUno,Canonico.axial,Matrix.of_apply,smul_eq_mul,
      Complex.ofReal_natCast,q1,q2]
  · have e : (∑ x : Fin s, ∑ y : Fin s,
        if x = i then if x = k then (s:ℂ)⁻¹ + (centrada D (x,y):ℂ)*z else 0 else 0) =
          if i = k then 1 else 0 := by
      rw [sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]
      by_cases hik : i = k
      · simp only [if_true,if_pos hik,hr0]
      · simp [hik]
    rw [e]
    simp only [Sum.inl.injEq]
    ring
  · have e : (∑ x : Fin s, ∑ y : Fin s,
        if x = i then if y = l then (s:ℂ)⁻¹ + (centrada D (x,y):ℂ)*z else 0 else 0) =
          (s:ℂ)⁻¹ + (centrada D (i,l):ℂ)*z := by
      rw [sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]
      simp
    rw [e]
    simp only [reduceCtorEq,if_false]
    field_simp
    ring
  · have e : (∑ x : Fin s, ∑ y : Fin s,
        if y = j then if x = k then (s:ℂ)⁻¹ + (centrada D (x,y):ℂ)*z else 0 else 0) =
          (s:ℂ)⁻¹ + (centrada D (k,j):ℂ)*z := by
      rw [sum_eq_single k (fun x _ hx => by simp [hx]) (by simp)]
      simp
    rw [e]
    simp only [reduceCtorEq,if_false]
    field_simp
    ring
  · have e : (∑ x : Fin s, ∑ y : Fin s,
        if y = j then if y = l then (s:ℂ)⁻¹ + (centrada D (x,y):ℂ)*z else 0 else 0) =
          if j = l then 1 else 0 := by
      rw [sum_comm,sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
      by_cases hjl : j = l
      · simp only [if_true,if_pos hjl,hc0]
      · simp [hjl]
    rw [e]
    simp only [Sum.inr.injEq]
    ring

/-! ## Inverso y determinante -/

section Lineal
variable {A : Matrix (Lado s) (Lado s) ℂ}

theorem hdAxialP (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1) (hs : 0 < s) :
    hdP s * Canonico.axial D = 0 := by
  have hsr : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 (i : Fin s) : ∑ j, (centrada D (i,j):ℂ) = 0 := by
    rw [← Complex.ofReal_sum]
    simp [centrada,sum_sub_distrib,hf i,mul_inv_cancel₀ hsr]
  have h2 (j : Fin s) : ∑ i, (centrada D (i,j):ℂ) = 0 := by
    rw [← Complex.ofReal_sum]
    simp [centrada,sum_sub_distrib,hc j,mul_inv_cancel₀ hsr]
  ext a b
  simp only [Matrix.mul_apply,hdP,proyUno,← mul_sum,Matrix.zero_apply]
  have : ∑ i, Canonico.axial D i b = 0 := by
    rw [Fintype.sum_sum_type]
    rcases b with k|l
    · simpa [Canonico.axial] using h1 k
    · simpa [Canonico.axial] using h2 l
  rw [this,mul_zero]

theorem hdFactor (h : hdP s * A = 0) (z : ℂ) : 1 + z • A + hdP s = (1 + hdP s) * (1 + z • A) := by
  rw [add_mul,one_mul,mul_add,mul_one,mul_smul_comm,h,smul_zero,add_zero]

theorem hdUno (hs : 0 < s) : (1 + hdP s).det = 2 ∧ (1 + hdP s)⁻¹ = 1 - (1/2:ℂ) • hdP s :=
  propiedadesUno (by exact_mod_cast hs : (0:ℝ) < s) (by simp; ring)

theorem hdDet (hs : 0 < s) (h : hdP s * A = 0) (z : ℂ) :
    (1 + z • A + hdP s).det = 2 * (1 + z • A).det := by
  rw [hdFactor h,Matrix.det_mul,(hdUno hs).1]

theorem hdInversa (hs : 0 < s) (h : hdP s * A = 0) (h' : A * hdP s = 0) {z : ℂ}
    (hz : (1 + z • A).det ≠ 0) :
    1 - (1 + z • A + hdP s)⁻¹ = Canonico.libre A z + (1/2:ℂ) • hdP s := by
  have hu : IsUnit (1 + z • A).det := isUnit_iff_ne_zero.mpr hz
  have hp : (1 + z • A)⁻¹ * hdP s = hdP s := by
    have e : (1 + z • A) * hdP s = hdP s := by rw [add_mul,one_mul,smul_mul_assoc,h',smul_zero,add_zero]
    conv_lhs => rw [← e,← mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul]
  have hl : Canonico.libre A z = 1 - (1 + z • A)⁻¹ := by
    have e : (1 + z • A)⁻¹ * (1 + z • A) = 1 := Matrix.nonsing_inv_mul _ hu
    rw [mul_add,mul_one] at e
    rw [Canonico.libre]
    exact eq_sub_of_add_eq' e
  rw [hdFactor h,Matrix.mul_inv_rev,(hdUno hs).2,mul_sub,mul_one,mul_smul_comm,hp,hl]
  abel

end Lineal

/-! ## Campo, sitios y determinante de la rama de la hoja -/

section Rama
variable {J p : ℕ} {C ρ b K r R : ℝ}
  {Y : DatosRama s s J p b C K r (lineas s) (lineas s) (ejesF s (lineas s)) (ejesC s (lineas s)) (camino D)}

theorem hdAxialP' (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1) (hs : 0 < s) :
    Canonico.axial D * hdP s = 0 := by
  have h := congrArg Matrix.transpose (hdAxialP hf hc hs)
  have h1 : (Canonico.axial D).transpose = Canonico.axial D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> rfl
  have h2 : (hdP s).transpose = hdP s := by ext i j; rfl
  rwa [Matrix.transpose_mul,h1,h2,Matrix.transpose_zero] at h

/-- Etiquetas de la hoja en el soporte del tablero. -/
def hdSoporte (s : ℕ) : Lado s ≃ soporte s (lineas s) :=
  (hdEtiqueta s).trans (ReinasFibras.Tubo.nombres s (lineas s))

theorem hdSoporteGram (hY : Y.x = camino D) (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (z : ℂ) :
    (soporteGram s (catalogo s (lineas s)) (lineas s) (ejesF s (lineas s)) (ejesC s (lineas s)) s
      Y.x z).submatrix (hdSoporte s) (hdSoporte s) = 1 + z • Canonico.axial D + hdP s := by
  rw [hY,← hdGram h hf hc z,← ReinasFibras.Tubo.renombra s Y.H]
  rfl

theorem hdDetRama (hY : Y.x = camino D) (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (z : ℂ) : detRama Y z = 2 * determinante D z := by
  rw [detRama,← Matrix.det_submatrix_equiv_self (hdSoporte s),hdSoporteGram hY h hf hc,
    hdDet h.tam (hdAxialP hf hc h.tam),ReinasTransferencias.Fisicas.axial]

theorem hdNoNulo (h : Clase D C ρ) (hg : R^2*ρ^2 < 1) {z : ℂ} (hz : ‖z‖ ≤ R) : determinante D z ≠ 0 := by
  rw [ReinasDiscos.Ancla.productoModos]
  exact prod_ne_zero_iff.mpr fun i _ => Complex.slitPlane_ne_zero (ReinasDiscos.Ancla.modoEnRama h hg hz i)

/-- Fuera de las líneas el campo es cero; dentro es una entrada del resolvente más una constante O(1/s). -/
theorem hdAristas (hY : Y.x = camino D) (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hg : R^2*ρ^2 < 1) (i j : Linea) :
    (∀ z : ℂ, ‖z‖ ≤ R → aristas Y i j z = 0) ∨ ∃ (a c : Lado s) (κ : ℂ), ‖κ‖ ≤ 1/s ∧
      ∀ z : ℂ, ‖z‖ ≤ R → aristas Y i j z = Canonico.libre (Canonico.axial D) z a c + κ := by
  have hs : (0:ℝ) < s := by exact_mod_cast h.tam
  by_cases hi : i ∈ soporte s (lineas s)
  · by_cases hj : j ∈ soporte s (lineas s)
    · right
      let a := (hdSoporte s).symm ⟨i,hi⟩
      let c := (hdSoporte s).symm ⟨j,hj⟩
      let q := proyeccion (soporte s (lineas s)) (soporte s (ejesF s (lineas s)))
        (soporte s (ejesC s (lineas s))) s ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨a,c,(1/2:ℂ) * hdP s a c + q,?_,?_⟩
      · have h1 : ‖(1/2:ℂ) * hdP s a c‖ = 1/(4*s) := by
          simp only [hdP,proyUno,norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
            RCLike.norm_two]
          field_simp
          ring
        have h2 : ‖q‖ ≤ 1/(2*s) := by
          have hu (k) : ‖signoEjes (soporte s (lineas s)) (soporte s (ejesF s (lineas s)))
              (soporte s (ejesC s (lineas s))) k‖ ≤ 1 := by
            unfold signoEjes
            split_ifs <;> simp
          simp only [q,proyeccion,proyUno,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
            RCLike.norm_two]
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (mul_le_one₀ (hu _) (norm_nonneg _) (hu _)) (by positivity)
        refine (norm_add_le _ _).trans ((add_le_add h1.le h2).trans ?_)
        rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) hs]
        nlinarith [mul_pos hs hs]
      · intro z hz
        have hd : (1 + z • Canonico.axial D).det ≠ 0 := by
          rw [ReinasTransferencias.Fisicas.axial]
          exact hdNoNulo h hg hz
        have h1 := hdInversa h.tam (hdAxialP hf hc h.tam) (hdAxialP' hf hc h.tam) hd
        rw [← hdSoporteGram hY h hf hc z,Matrix.inv_submatrix_equiv] at h1
        have h2 := congrFun (congrFun h1 a) c
        have h3 : (1 : Matrix (Lado s) (Lado s) ℂ) a c =
            (1 : Matrix (soporte s (lineas s)) (soporte s (lineas s)) ℂ) ⟨i,hi⟩ ⟨j,hj⟩ := by
          simp only [Matrix.one_apply,a,c,EmbeddingLike.apply_eq_iff_eq]
        simp only [Matrix.sub_apply,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
          h3,a,c,Equiv.apply_symm_apply] at h2
        simp only [aristas,extiendeCero,dif_pos hi,dif_pos hj,Matrix.add_apply,Matrix.sub_apply]
        rw [h2]
        simp only [a,c,q]
        ring
    · left
      intro z _
      simp only [aristas,extiendeCero,dif_pos hi,dif_neg hj]
  · left
    intro z _
    simp only [aristas,extiendeCero,dif_neg hi]

/-- En la hoja no hay casillas de cuatro líneas. -/
theorem hdSitios (F : Finset ReinasCoste.Fam) (i j : Fin s) (z : ℂ) : sitios Y F i j z = 0 := by
  have h : ReinasMascara.cuatro i j ∉ fibrasFila (catalogo s (lineas s)) (lineas s) := by
    intro h
    have h' := (mem_filter.mp h).1
    rw [catalogoHoja] at h'
    obtain ⟨x,_,hx⟩ := mem_image.mp h'
    have h1 := ReinasMascara.cardCuatro i j
    rw [← hx] at h1
    have h2 := card_le_two (a:=x.1.val) (b:=s+x.2.val)
    simp only [par] at h1
    omega
  simp [sitios,sitio,h]

end Rama

/-! ## La rama del logaritmo -/

section Logaritmo
variable {C ρ R : ℝ}

theorem hdExp (h : Clase D C ρ) (hg : R^2*ρ^2 < 1) {z : ℂ} (hz : ‖z‖ ≤ R) :
    Complex.exp (-2*logRaiz D z) = determinante D z := by
  rw [logRaiz,show ∀ u : ℂ, -2 * (-u/2) = u from fun u => by ring,Complex.exp_sum,
    ReinasDiscos.Ancla.productoModos]
  exact prod_congr rfl fun i _ => Complex.exp_log (Complex.slitPlane_ne_zero
    (ReinasDiscos.Ancla.modoEnRama h hg hz i))

/-- Cerca del origen es la rama principal del determinante. -/
theorem hdLogGermen (h : Clase D C ρ) (hR : 0 < R) (hg : R^2*ρ^2 < 1) :
    logRaiz D =ᶠ[𝓝 0] fun z => -Complex.log (determinante D z) / 2 := by
  have h0 : logRaiz D 0 = 0 := by simp [logRaiz]
  have hc : ContinuousAt (fun z => ‖(-2:ℂ)*logRaiz D z‖) 0 :=
    (continuousAt_const.mul ((ReinasDiscos.Ancla.logRaizAnalitico h hg).differentiableAt
      (closedBall_mem_nhds _ hR)).continuousAt).norm
  filter_upwards [hc.eventually (gt_mem_nhds (show ‖(-2:ℂ)*logRaiz D 0‖ < Real.pi by
    rw [h0,mul_zero,norm_zero];exact Real.pi_pos)),closedBall_mem_nhds (0:ℂ) hR] with z hz hz'
  have hh := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
  rw [← hdExp h hg (mem_closedBall_zero_iff.mp hz'),Complex.log_exp hh.1 hh.2.le]
  ring

/-- En z = 1 es real. -/
theorem hdLogUno (h : Clase D C ρ) (hR : 1 ≤ R) (hg : R^2*ρ^2 < 1) :
    logRaiz D 1 = ((-Real.log ‖determinante D 1‖/2 : ℝ) : ℂ) := by
  have hm (i : Fin s) : 0 < 1 - ReinasDiscos.Ancla.modo D i := by
    have h1 := ReinasDiscos.Ancla.modoPonderado h (z:=1) (R:=R) (by simpa using hR) i
    have h2 : ReinasDiscos.Ancla.modo D i ≤ R^2*ReinasDiscos.Ancla.modo D i :=
      le_mul_of_one_le_left (ReinasDiscos.Ancla.modoNoNeg D i) (one_le_pow₀ hR)
    linarith [h1.2]
  have h1 : determinante D 1 = ((∏ i, (1-ReinasDiscos.Ancla.modo D i) : ℝ) : ℂ) := by
    rw [ReinasDiscos.Ancla.productoModos]
    push_cast
    simp
  have h2 : 0 < ∏ i, (1-ReinasDiscos.Ancla.modo D i) := prod_pos fun i _ => hm i
  rw [h1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h2,Real.log_prod _ _ fun i _ => (hm i).ne',logRaiz]
  push_cast
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_log (hm i).le]
  simp

end Logaritmo

end
end ReinasLlegadaSeis
