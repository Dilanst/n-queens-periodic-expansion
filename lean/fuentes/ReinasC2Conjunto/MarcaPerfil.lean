import ReinasC2Conjunto.Marca

/-! Lista y numeración canónicas de un representante del catálogo axial. -/
namespace ReinasC2Conjunto.Marca
open Finset ReinasMarca ReinasCoste ReinasCoste.Diagrama ReinasConjunto ReinasC2Radios
open ReinasC2Comparacion.Catalogo (modelos modelo datos amplitud signo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3100
variable {m g : ℕ} {D : Diagrama}

def perfil (D : Diagrama) : Σ k : ℕ, Lista k :=
  ⟨D.m,fun i => (D.puertos i - 3, decide (D.fam i = .R))⟩

def valencias (x : Lista m) (i : ℕ) := if h : i < m then aridad (x ⟨i,h⟩) else 0
def colores (x : Lista m) (i : ℕ) := if h : i < m then familia (x ⟨i,h⟩).2 else Fam.R

def dibuja (x : Lista m) (τ : Puerto → Puerto) :=
  ReinasC2Comparacion.Catalogo.arma m (valencias x) (colores x) τ

theorem leePerfil (x : Lista m) (τ : Puerto → Puerto) :
    perfil (dibuja x τ) = ⟨m,x⟩ := by
  change (⟨m, fun i : Fin m => (valencias x i - 3,decide (colores x i = .R))⟩ :
    Σ k : ℕ, Lista k) = _
  refine congrArg (fun f : Lista m => (⟨m,f⟩ : Σ k : ℕ, Lista k)) (funext fun i => ?_)
  have hi := i.isLt
  apply Prod.ext
  · simp [valencias,hi,aridad]
  simp only [colores,dif_pos hi,Fin.eta]
  cases h : (x i).2 <;> simp [familia,show Fam.C ≠ Fam.R by decide,h]

theorem normal (hd : D ∈ modelos g) : dibuja (perfil D).2 D.par = D := by
  obtain ⟨hv,_,_,_,_,hf⟩ := datos.mp (modelo hd).1
  have hl : valencias (perfil D).2 = D.puertos := by
    funext i
    by_cases hi : i < D.m
    · simp only [valencias,perfil,dif_pos hi,aridad]
      exact Nat.sub_add_cancel (v_puertos hv hi)
    simp only [valencias,perfil,dif_neg hi,(v_norm hv (le_of_not_gt hi)).1]
  have hc : colores (perfil D).2 = D.fam := by
    funext i
    by_cases hi : i < D.m
    · have hi' : D.fam i = .R ∨ D.fam i = .C := hf ⟨i,hi⟩
      rcases hi' with he|he <;> simp [colores,perfil,hi,familia,he,show Fam.C ≠ Fam.R by decide]
    simp only [colores,perfil,dif_neg hi,(v_norm hv (le_of_not_gt hi)).2]
  unfold dibuja
  rw [hl,hc]
  exact ReinasC2Comparacion.Catalogo.recupera hd

theorem aprobada (hd : D ∈ modelos (g+2)) :
    perfil D ∈ (range (2*(g+1)+1+1)).sigma (fun k => listas k (2*(g+1)+1)) := by
  obtain ⟨he,hl,_⟩ := ReinasC2Comparacion.Catalogo.grado (modelo hd).1
  have hv := (datos.mp (modelo hd).1).1
  have hx : grado (perfil D).2 = ∑ i ∈ range D.m, (D.puertos i - 2) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => D.puertos k - 2) D.m]
    refine sum_congr rfl fun i _ => ?_
    change D.puertos i - 3 + 1 = D.puertos i - 2
    have := v_puertos hv i.isLt
    omega
  exact mem_sigma.mpr ⟨mem_range.mpr (show D.m < _ by omega),enLista.mpr (by omega)⟩

theorem valorPerfil (hd : D ∈ modelos g) :
    amplitud D = (precio (perfil D).2 * ReinasC2Comparacion.Catalogo.resto D) /
      (perfil D).1.factorial := by
  have hv := (datos.mp (modelo hd).1).1
  have hc : precio (perfil D).2 = ∏ i : Fin D.m, pesoNudo (D.puertos i) := by
    refine prod_congr rfl fun i _ => ?_
    change pesoNudo (D.puertos i - 3 + 3) = _
    rw [Nat.sub_add_cancel (v_puertos hv i.isLt)]
  rw [amplitud,hc]
  change _ = _ / (D.m.factorial:ℝ)
  ring

def seleccion (g : ℕ) (x : Lista m) :=
  (modelos g).filter fun D => perfil D = ⟨m,x⟩

theorem recuperacion (x : Lista m) (hd : D ∈ seleccion g x) : dibuja x D.par = D := by
  obtain ⟨hv,he⟩ := mem_filter.mp hd
  have hh := normal hv
  rw [he] at hh
  exact hh

theorem familias (g : ℕ) :
    (∑ D ∈ modelos (g+2), amplitud D / 4) =
    ∑ m ∈ range (2*(g+1)+1+1), (∑ x ∈ listas m (2*(g+1)+1), precio x *
      ∑ D ∈ seleccion (g+2) x, ReinasC2Comparacion.Catalogo.resto D / 4) / m.factorial := by
  rw [← sum_fiberwise_of_maps_to (g:=perfil)
    (t:=(range (2*(g+1)+1+1)).sigma (fun k => listas k (2*(g+1)+1)))
    (fun D hD => aprobada hD) (fun D => amplitud D / 4),sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,Finset.sum_div]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hv,he⟩ := mem_filter.mp hD
  rw [valorPerfil hv,he]
  dsimp only
  ring

variable (x : Lista m)
def puerto : Puertos x → Puerto
  | none => .marca
  | some ⟨i,j⟩ => .nudo i j

theorem distinto : Function.Injective (puerto x) := by
  rintro (_|⟨i,j⟩) (_|⟨k,l⟩) h <;> try rfl
  · cases h
  · cases h
  have hh := Puerto.nudo.inj h
  obtain rfl : i = k := Fin.ext hh.1
  obtain rfl : j = l := Fin.ext hh.2
  rfl

theorem esPuerto (p : Puertos x) : puerto x p ∈ (dibuja x id).Puertos := by
  rcases p with _|⟨i,j⟩
  · exact (marca_mem _).mpr rfl
  apply (nudo_mem _ _ _).mpr
  refine ⟨i.isLt,?_⟩
  change j.val < valencias x i
  simp [valencias]

def incluye (p : Puertos x) : (dibuja x id).Puertos := ⟨puerto x p,esPuerto x p⟩

theorem cubre : Function.Bijective (incluye x) := by
  refine ⟨fun i j h => distinto x (congrArg Subtype.val h),?_⟩
  rintro ⟨p,hp⟩
  cases p with
  | marca => exact ⟨none,rfl⟩
  | sitio i F => exact absurd ((sitio_mem _ _ _).mp hp).1 (Nat.not_lt_zero i)
  | nudo i j =>
    obtain ⟨hi,hj⟩ := (nudo_mem _ _ _).mp hp
    change i < m at hi
    change j < valencias x i at hj
    rw [valencias,dif_pos hi] at hj
    exact ⟨some ⟨⟨i,hi⟩,⟨j,hj⟩⟩,rfl⟩

def puertosEquiv : Fin (tam x) ≃ (dibuja x id).Puertos :=
  (num x).symm.trans (Equiv.ofBijective (incluye x) (cubre x))

theorem compatibilidad (p q : Fin (tam x)) :
    Wick.mismo (clase x) p q ↔
      (puertosEquiv x p).val.vertice = (puertosEquiv x q).val.vertice := by
  obtain ⟨p,rfl⟩ := (num x).surjective p
  obtain ⟨q,rfl⟩ := (num x).surjective q
  change clase x (num x p) = clase x (num x q) ↔
    (puerto x ((num x).symm (num x p))).vertice =
    (puerto x ((num x).symm (num x q))).vertice
  rcases p with _|⟨i,j⟩ <;> rcases q with _|⟨k,l⟩ <;>
    simp [clase,puerto,Puerto.vertice,Fin.ext_iff]

theorem inicial : (puertosEquiv x (num x none)).val = .marca := by
  change puerto x ((num x).symm (num x none)) = _
  rw [Equiv.symm_apply_apply,puerto]

theorem lectura (τ : Puerto → Puerto) (p : Fin (tam x)) :
    pendiente x p = if (puertosEquiv x p).val = .marca then 0
        else signo ((dibuja x τ).famP (puertosEquiv x p).val) := by
  obtain ⟨p,rfl⟩ := (num x).surjective p
  change pendiente x (num x p) = if puerto x ((num x).symm (num x p)) = .marca then 0
    else signo ((dibuja x τ).famP (puerto x ((num x).symm (num x p))))
  rcases p with _|⟨i,j⟩ <;>
    simp [pendiente,clase,puerto,famP,dibuja,ReinasC2Comparacion.Catalogo.arma,colores]

end
end ReinasC2Conjunto.Marca

/-! Las numeraciones de los dos extremos pueden estar invertidas. El factor
se paga una sola vez y la simetría de la covarianza preserva su valor. -/
namespace ReinasC2Conjunto.Marca
open Finset ReinasMarca ReinasCoste ReinasCoste.Diagrama ReinasConjunto ReinasC2Radios
open ReinasC2Comparacion.Catalogo (modelos modelo datos punta enPunta unica signo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 3000

def signoP (D : Diagrama) (p : Puerto) : ℝ :=
  if p = .marca then 0 else signo (D.famP p)

theorem primerPeso {g : ℕ} {D : Diagrama} (hd : D ∈ modelos g) :
    (∏ p ∈ D.primeros, Wick.cruce (signoP D p) (signoP D (D.par p))) =
       ReinasC2Comparacion.Catalogo.resto D / 4 := by
  obtain ⟨hv,_,hm,_⟩ := datos.mp (modelo hd).1
  have h : Wick.cruce (signoP D (punta D)) (signoP D (D.par (punta D))) = 1/4 := by
    have hi := (v_par hv ((marca_mem D).mpr hm)).2.1
    unfold punta
    split <;> simp [Wick.cruce,signoP,hi]
  have he : (∏ p ∈ D.primeros.erase (punta D), Wick.cruce (signoP D p) (signoP D (D.par p))) =
      ReinasC2Comparacion.Catalogo.resto D := by
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    have hn : ¬ (p = .marca ∨ D.par p = .marca) := fun he => hne (unica hv hp he)
    obtain ⟨a,b⟩ := not_or.mp hn
    simp only [signoP,if_neg a,if_neg b]
  rw [← prod_erase_mul _ _ (enPunta hv hm),he,h]
  ring

theorem cambiaOrden {d : ℕ} {D : Diagrama} (u : Fin d ≃ ↥D.Puertos)
    {σ : Fin d → Fin d} (hσ : σ ∈ Wick.pareos univ)
    (hp : ∀ i, D.par (u i).val = (u (σ i)).val) :
    Wick.valor (fun i j => Wick.cruce (signoP D (u i).val) (signoP D (u j).val)) univ σ =
    ∏ p ∈ D.primeros, Wick.cruce (signoP D p) (signoP D (D.par p)) := by
  have hi (i : Fin d) := (Wick.test.mp hσ i).1
  have ne (i : Fin d) : σ i ≠ i := (Wick.test.mp hσ i).2.mpr (mem_univ i)
  have inj : Function.Injective (fun i => (u i).val) :=
    fun _ _ h => u.injective (Subtype.ext h)
  have nd (i : Fin d) : (u (σ i)).val.orden ≠ (u i).val.orden :=
    fun h => ne i (inj (orden_inj h))
  let f (i : Fin d) := if (u i).val.orden < (u (σ i)).val.orden then (u i).val else (u (σ i)).val
  have hf (i : Fin d) : f (σ i) = f i := by
    unfold f
    rw [hi]
    have hn := nd i
    split_ifs <;> first | rfl | omega
  have tiene (i : Fin d) : f i ∈ D.primeros := by
    unfold f
    split
    next h => exact mem_filter.mpr ⟨(u i).property,by rw [hp]; exact h⟩
    next h =>
      refine mem_filter.mpr ⟨(u (σ i)).property,?_⟩
      rw [hp,hi]
      exact lt_of_le_of_ne (le_of_not_gt h) (nd i)
  unfold Wick.valor Wick.factor
  rw [← Finset.prod_filter]
  refine prod_bij (fun i _ => f i) (fun i _ => tiene i) ?_ ?_ ?_
  · intro i h j k a
    have ha := (mem_filter.mp h).2
    have hb := (mem_filter.mp k).2
    change f i = f j at a
    unfold f at a
    split_ifs at a
    · exact inj a
    · have h' : i = σ j := inj a
      rw [h',hi] at ha
      exact absurd ha (not_lt.mpr hb.le)
    · have h' : σ i = j := inj a
      rw [← h',hi] at hb
      exact absurd hb (not_lt.mpr ha.le)
    · have h' := congrArg σ (inj a)
      rwa [hi,hi] at h'
  · intro q hq
    obtain ⟨hm,ha⟩ := mem_filter.mp hq
    obtain ⟨i,he⟩ := u.surjective ⟨q,hm⟩
    have he' : (u i).val = q := congrArg Subtype.val he
    rw [← he',hp] at ha
    have h : f i = q := by unfold f; rw [if_pos ha,he']
    rcases lt_or_gt_of_ne (ne i) with hl|hl
    · have hlt : σ i < σ (σ i) := by rw [hi]; exact hl
      exact ⟨σ i,mem_filter.mpr ⟨mem_univ _,hlt⟩,(hf i).trans h⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hl⟩,h⟩
  intro i _
  dsimp only
  unfold f
  split
  · rw [hp]
  rw [hp,hi,Wick.cruce,Wick.cruce,mul_comm (signoP D (u i).val)]

end
end ReinasC2Conjunto.Marca

namespace ReinasC2Conjunto.Marca
open Finset ReinasCoste ReinasCoste.Diagrama ReinasConjunto ReinasC2Radios ReinasRecorte
open ReinasC2Comparacion.Catalogo (modelos modelo datos)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 3600
variable {m g : ℕ} (x : Lista m) {τ : Puerto → Puerto} {D : Diagrama}

theorem aridades (hx : x ∈ listas m (2*(g+1)+1)) :
    (∑ i ∈ range m, valencias x i) + 1 = 2*(g+2+m) := by
  have he (i : Fin m) : valencias x i = exceso (x i) + 2 := by
    rw [valencias,dif_pos i.isLt]
    rfl
  have hh := enLista.mp hx
  unfold grado at hh
  rw [← Fin.sum_univ_eq_sum_range (valencias x) m]
  simp only [he,sum_add_distrib,hh,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  ring

theorem listo (hx : x ∈ listas m (2*(g+1)+1))
    (hp : Empareja (dibuja x id).Puertos τ) (hc : (dibuja x τ).Conexo) :
    dibuja x τ ∈ seleccion (g+2) x := by
  refine mem_filter.mpr ⟨?_,leePerfil x τ⟩
  refine ReinasC2Comparacion.Catalogo.realiza
    (m:=m) (l:=valencias x) (F:=colores x) (σ:=τ) ?_ ?_ ?_ (aridades x hx) hp hc
  · intro i hi
    rw [valencias,dif_pos hi]
    unfold aridad
    omega
  · intro i hi
    simp [valencias,colores,not_lt.mpr hi]
  · intro i
    rw [colores,dif_pos i.isLt]
    unfold familia
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem deVuelta (hd : D ∈ seleccion g x) :
    Empareja (dibuja x id).Puertos D.par ∧ (dibuja x D.par).Conexo := by
  have hv := (mem_filter.mp hd).1
  have hh := recuperacion x hd
  have hp := ReinasC2Comparacion.Catalogo.empareja hv
  have he : (dibuja x id).Puertos = D.Puertos := by
    change (dibuja x D.par).Puertos = D.Puertos
    exact congrArg Diagrama.Puertos hh
  rw [he,hh]
  exact ⟨hp,(datos.mp (modelo hv).1).2.1⟩

theorem todosPuertos : soporte x univ = univ := by
  ext p
  simp [soporte,Wick.eleva]

theorem valorNumerado {σ : Fin (tam x) → Fin (tam x)}
    (hd : dibuja x τ ∈ seleccion g x) (hσ : σ ∈ Wick.pareos univ)
    (hp : ∀ i, τ (puertosEquiv x i).val = (puertosEquiv x (σ i)).val) :
    Wick.valor (fun i j => Wick.cruce (pendiente x i) (pendiente x j)) univ σ =
      ReinasC2Comparacion.Catalogo.resto (dibuja x τ) / 4 := by
  have he : pendiente x = fun i => signoP (dibuja x τ) (puertosEquiv x i).val :=
    funext (lectura x τ)
  rw [he]
  exact (cambiaOrden (D:=dibuja x τ) (puertosEquiv x) hσ hp).trans
    (primerPeso (mem_filter.mp hd).1)

end
end ReinasC2Conjunto.Marca
