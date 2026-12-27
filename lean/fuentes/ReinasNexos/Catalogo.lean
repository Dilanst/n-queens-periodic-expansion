import ReinasNexos.Cadenas
import ReinasNexos.Nudos

namespace ReinasNexos.Catalogo
open Finset ReinasExtraccion ReinasCorrespondencia ReinasRecorte ReinasEmpareja ReinasRamas
open ReinasCoste (Diagrama Tablero sumasFinitas)
open DosSitios (reducida sinExceso)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2000

variable {D : Diagrama} {T : Tablero} {X : Campos T} {E : Etiquetas X}

/-- Se distinguen los dos enlaces abiertos entre cúbicos de la vuelta
sobre el mismo nudo. Con dos sitios ordinarios, tienen que coincidir. -/
def soporte (A : Ficha D) : Prop :=
  (D.q = 0 ∧ (Cadenas.Retorno A ∨ Cadenas.Paralelas A)) ∨
  (0 < D.q ∧ (libres A).card = D.f ∧ D.xb = (marcaIdentidad A).card ∧
    D.k = paresElementales A + longitudTotal A ∧
    (D.q = 2 → D.rango = 2 ∧ ∀ i j, D.Mismo i j))

theorem coste (h : Vacio.SinVuelta E) (hv : D.Valido) (hc : D.Conexo)
    (i : (redAbierta X D).indice) (hg : grados (fichasRed E) D i = (2,1))
    (hp : (redAbierta X D).peso i ≠ 0) :
    D.coste = 1 ∧ soporte (fichasRed E D i) := by
  by_cases hq : D.q = 0
  · obtain ⟨hj,hp'⟩ := Cadenas.clasifica h hv hc hq i hg hp
    exact ⟨hj,.inl ⟨hq,hp'⟩⟩
  have hb : gradoAuxiliar (fichasRed E D i) = 1 := congrArg Prod.snd hg
  have ha := (DosSitios.soporta h hv hc i hg hp).1
  have hn := Nat.pos_of_ne_zero hq
  have hj := Nudos.pagosOrdinarios _ hv hc hb ha hn
  exact ⟨hj.1,.inr ⟨hn,hj.2⟩⟩

theorem desaparece (h : Vacio.SinVuelta E) (S : Finset Diagrama)
    (hS : ∀ d ∈ S, d.Valido ∧ d.Conexo ∧ d.coste ≠ 1) :
    reducida E S = 0 := by
  refine sum_eq_zero fun d hd => sum_eq_zero fun i hi => ?_
  by_contra hp
  obtain ⟨hv,hc,hj⟩ := hS d hd
  exact hj (coste h hv hc i (mem_filter.mp (mem_filter.mp hi).1).2 hp).1

def suma (E : Etiquetas X) (S : Finset Diagrama) : ℂ :=
  ∑ d ∈ S, ∑ i ∈ (((redAbierta X d).claves.filter fun i =>
    grados (fichasRed E) d i = (2,1)).filter fun i =>
      sinExceso (fichasRed E d i)).filter (fun i => soporte (fichasRed E d i)),
    (redAbierta X d).peso i

theorem conserva (h : Vacio.SinVuelta E) (S : Finset Diagrama)
    (hS : ∀ d ∈ S, d.Valido ∧ d.Conexo) : reducida E S = suma E S := by
  unfold suma reducida
  refine sum_congr rfl fun d hd => ?_
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro i hi hn
  by_contra hp
  obtain ⟨hv,hc⟩ := hS d hd
  exact hn (mem_filter.mpr ⟨hi,(coste h hv hc i (mem_filter.mp (mem_filter.mp hi).1).2 hp).2⟩)

variable {s : ℕ} {K : ℝ}

def vacio (M : Motor s K) := (s:ℂ) * suma M.etiquetas (sumasFinitas 1 M.T).1.choose
def marca (M : Motor s K) := (s:ℂ) * suma M.etiquetas
  ((sumasFinitas 1 M.T).2.choose.filter Nudos.lista)

theorem dos (M : Motor s K) (h : Vacio.SinVuelta M.etiquetas) :
    ReinasEmpareja.Cierre.vacioDos M = vacio M ∧
    ReinasEmpareja.Cierre.marcaDos M = marca M := by
  constructor
  · unfold ReinasEmpareja.Cierre.vacioDos vacio
    rw [sum_eq_single_of_mem 1 (by decide)]
    · congr 1
      apply conserva h
      intro D hD
      obtain ⟨hv,hc,_,_⟩ := ((sumasFinitas 1 M.T).1.choose_spec.1 D).mp hD
      exact ⟨hv,hc⟩
    intro j _ hj
    apply desaparece h
    intro D hD
    obtain ⟨hv,hc,_,he⟩ := ((sumasFinitas j M.T).1.choose_spec.1 D).mp hD
    exact ⟨hv,hc,by omega⟩
  · unfold ReinasEmpareja.Cierre.marcaDos marca
    rw [sum_eq_single_of_mem 0 (by decide)]
    · congr 1
      refine (Nudos.filtraUno M.etiquetas).trans ?_
      apply conserva h
      intro D hD
      obtain ⟨hv,hc,_,_⟩ := ((sumasFinitas 1 M.T).2.choose_spec.1 D).mp (mem_filter.mp hD).1
      exact ⟨hv,hc⟩
    intro j _ hj
    apply desaparece h
    intro D hD
    obtain ⟨hv,hc,_,he⟩ := ((sumasFinitas (j+1) M.T).2.choose_spec.1 D).mp hD
    exact ⟨hv,hc,by omega⟩

end
end ReinasNexos.Catalogo
